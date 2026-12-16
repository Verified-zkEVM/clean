extern crate alloc;

mod common;

mod generated {
    include!("generated/fibonacci_ensemble.rs");
}

use clean_backend::witness_generation::{Interaction, WitnessField, WitnessGenerationError};
use clean_backend::StarkConfig;
use clean_backend::{
    EnsembleKey, EnsembleProvingError, EnsembleShapeError, EnsembleVerificationError,
    GeneratedAirSpec, GeneratedEnsemble,
};
use common::setup;
use p3_baby_bear::BabyBear;
use p3_commit::ExtensionMmcs;
use p3_field::Field;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_fri::{FriParameters, HidingFriPcs};
use p3_koala_bear::KoalaBear;
#[cfg(not(debug_assertions))]
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::Matrix;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use rand::rngs::{SmallRng, StdRng};
use rand::SeedableRng;
use std::time::Instant;

fn field(value: u64) -> BabyBear {
    BabyBear::from_u64(value)
}

#[test]
fn extracted_rust_generates_fibonacci_ensemble_witness() {
    let witness = generated::generate(
        &[field(32), field(5), field(226)],
        &[],
        setup::MINIMUM_TRACE_HEIGHT,
    )
    .expect("extracted Rust witness generation failed");

    assert_eq!(
        witness.tables.iter().map(Vec::len).collect::<Vec<_>>(),
        vec![32, 32, 256]
    );
    let bytes = witness.tables[2]
        .iter()
        .map(|row| row[1])
        .collect::<Vec<_>>();
    assert_eq!(
        bytes
            .iter()
            .map(|value| value.as_canonical_u64())
            .sum::<u64>(),
        32
    );
    assert_eq!(
        bytes.iter().map(|value| value.as_canonical_u64()).max(),
        Some(2)
    );
}

#[test]
fn extracted_rust_coalesces_repeated_chip_pulls() {
    let witness = generated::generate(
        &[field(400), field(219), field(61)],
        &[],
        setup::MINIMUM_TRACE_HEIGHT,
    )
    .expect("extracted Rust witness generation failed");

    assert_eq!(
        witness.tables.iter().map(Vec::len).collect::<Vec<_>>(),
        vec![512, 512, 256]
    );
}

/// Without steps, the verifier's push and pull cancel, so the Fibonacci and addition tables are
/// empty and only the byte table has an AIR. One key proves statements with and without them.
#[test]
fn extracted_fibonacci_air_proves_with_empty_tables() {
    let mut key = setup::test_key(7);
    for (public_values, heights) in [
        (vec![field(0), field(0), field(1)], vec![0, 0, 256]),
        (vec![field(32), field(5), field(226)], vec![32, 32, 256]),
        (vec![field(0), field(0), field(1)], vec![0, 0, 256]),
    ] {
        let traces = generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT)
            .expect("extracted Rust witness generation failed")
            .into_traces()
            .expect("invalid extracted traces");
        let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
        assert_eq!(trace_heights, heights);

        let statement =
            generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
                .expect("invalid generated AIR shape");
        let proof = key
            .prove(&statement, traces, &public_values)
            .expect("invalid proving shape");
        key.verify(&statement, &proof, &public_values)
            .expect("Fibonacci proof failed verification");
    }
}

/// The same statement and key handle empty, partially filled, and full demand tables.
#[test]
fn fixed_profile_keeps_the_same_shape_for_all_runs() {
    use generated::fixed;
    let minimum = setup::MINIMUM_TRACE_HEIGHT;
    let heights = [32, 64, 256];
    let statement = fixed::Statement::<BabyBear>::new(&heights, minimum).unwrap();
    let mut key = setup::test_key(7);
    for (steps, x, y) in [(0, 0, 1), (3, 2, 3), (32, 5, 226)] {
        let public = [field(steps), field(x), field(y)];
        let witness = fixed::generate(&public, &[], minimum).unwrap();
        for table in &witness.tables[..2] {
            for (i, row) in table.iter().enumerate() {
                assert_eq!(row.last(), Some(&field(u64::from(i < steps as usize))));
            }
        }
        // The unconditional byte lookup in add8 must also be disabled on padding rows.
        assert_eq!(
            witness.tables[2].iter().map(|r| r[1]).sum::<BabyBear>(),
            field(steps)
        );
        let traces = witness.into_traces().unwrap();
        assert_eq!(
            traces.iter().map(Matrix::height).collect::<Vec<_>>(),
            heights
        );
        let proof = key.prove(&statement, traces, &public).unwrap();
        key.verify(&statement, &proof, &public).unwrap();
    }
}

/// Removing a required step still violates the Fibonacci channel balance.
#[cfg(not(debug_assertions))]
#[test]
fn disabling_a_required_step_fails_verification() {
    use generated::fixed;
    let minimum = setup::MINIMUM_TRACE_HEIGHT;
    let statement = fixed::Statement::<BabyBear>::new(&[32, 64, 256], minimum).unwrap();
    let mut key = setup::test_key(7);
    let public = [field(3), field(2), field(3)];
    let mut witness = fixed::generate(&public, &[], minimum).unwrap();
    *witness.tables[0][1].last_mut().unwrap() = field(0);
    let proof = key
        .prove(&statement, witness.into_traces().unwrap(), &public)
        .unwrap();
    assert!(matches!(
        key.verify(&statement, &proof, &public),
        Err(EnsembleVerificationError::Proof(_))
    ));
}

#[test]
fn fixed_profile_rejects_overflow_and_other_shapes() {
    use generated::fixed;
    let minimum = setup::MINIMUM_TRACE_HEIGHT;
    let error = fixed::generate(&[field(33), field(226), field(231)], &[], minimum).unwrap_err();
    assert!(error.to_string().contains("exceeds its capacity"));
    assert!(fixed::generate(&[field(0), field(0), field(1)], &[], 64).is_err());
    for heights in [[0, 0, 256], [16, 64, 256], [32, 128, 256]] {
        assert!(fixed::Statement::<BabyBear>::new(&heights, minimum).is_err());
    }
}

#[test]
fn disabled_rows_allow_arbitrary_cells_but_selectors_are_boolean() {
    use generated::fixed::Ensemble;
    for component in 0..2 {
        let mut row = vec![field(7); Ensemble::WIDTHS[component]];
        *row.last_mut().unwrap() = field(0);
        assert!(Ensemble::constraints(component, &row)
            .iter()
            .all(|x| *x == field(0)));
        assert!(Ensemble::interactions(component, &row)
            .iter()
            .all(|i| i.multiplicity == field(0)));
        *row.last_mut().unwrap() = field(2);
        assert_ne!(Ensemble::constraints(component, &row)[0], field(0));
    }
}

#[test]
fn extracted_fibonacci_air_proves_and_verifies() {
    let mut key = setup::test_key(7);
    let public_values = vec![field(4096), field(59), field(29)];
    let witness_started = Instant::now();
    let witness = generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted Rust witness generation failed");

    let traces = witness.into_traces().expect("invalid extracted traces");
    assert_eq!(
        traces.iter().map(Matrix::height).collect::<Vec<_>>(),
        vec![4096, 512, 256]
    );
    assert_eq!(
        traces.iter().map(Matrix::width).collect::<Vec<_>>(),
        vec![5, 5, 1]
    );

    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    let witness_elapsed = witness_started.elapsed();
    let proving_started = Instant::now();
    let proof = key
        .prove(&statement, traces, &public_values)
        .expect("invalid proving shape");
    let proving_elapsed = proving_started.elapsed();
    let proof_json_bytes = serde_json::to_vec(&proof)
        .expect("proof serialization failed")
        .len();
    let verification_started = Instant::now();
    key.verify(&statement, &proof, &public_values)
        .expect("extracted Fibonacci AIR proof failed verification");
    eprintln!(
        "4096 steps: witness+padding={witness_elapsed:?}, proving={proving_elapsed:?}, \
         verification={:?}, proof_json={proof_json_bytes} bytes",
        verification_started.elapsed()
    );
}

#[test]
fn ensemble_api_reports_shape_errors() {
    let mut key = setup::test_key(7);
    let public_values = vec![field(32), field(5), field(226)];
    let witness = generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted Rust witness generation failed");
    let traces = witness.into_traces().expect("invalid extracted traces");
    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    assert_eq!(statement.component_count(), 3);
    assert_eq!(statement.trace_heights(), trace_heights);
    assert_eq!(
        statement
            .interaction_counts()
            .clone()
            .into_iter()
            .collect::<Vec<_>>(),
        [("add8", 64), ("bytes", 288), ("fibonacci", 66)]
    );
    let different_dynamic_shape =
        generated::Statement::<BabyBear>::new(&[64, 32, 256], setup::MINIMUM_TRACE_HEIGHT)
            .expect("valid alternative dynamic shape");
    assert!(matches!(
        key.prove(&different_dynamic_shape, traces.clone(), &public_values,),
        Err(EnsembleProvingError::Shape(
            EnsembleShapeError::StatementTraceHeight {
                component: 0,
                expected: 64,
                actual: 32,
            }
        ))
    ));
    let mut traces = traces;
    traces.pop();

    assert!(matches!(
        key.prove(&statement, traces, &public_values),
        Err(EnsembleProvingError::Shape(
            EnsembleShapeError::TraceCount {
                expected: 3,
                actual: 2,
            }
        ))
    ));
    assert!(matches!(
        generated::Statement::<BabyBear>::new(&trace_heights[..2], setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleShapeError::ComponentCount {
            expected: 3,
            trace_heights: 2,
        })
    ));
    let mut wrong_fixed_height = trace_heights.clone();
    wrong_fixed_height[2] = 128;
    assert!(matches!(
        generated::Statement::<BabyBear>::new(&wrong_fixed_height, setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleShapeError::FixedTraceHeight {
            component: 2,
            expected: 256,
            actual: 128,
        })
    ));

    // only demand-generated tables may be empty
    assert!(matches!(
        generated::Statement::<BabyBear>::new(&[32, 32, 0], setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleShapeError::TraceHeight {
            component: 2,
            height: 0,
        })
    ));
    assert!(matches!(
        generated::Statement::<BabyBear>::new(&[2, 32, 256], setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleShapeError::TraceHeight {
            component: 0,
            height: 2,
        })
    ));
    assert!(matches!(
        generated::Statement::<BabyBear>::new(&trace_heights, 3),
        Err(EnsembleShapeError::MinimumHeight { height: 3 })
    ));
    assert!(matches!(
        GeneratedEnsemble::<BabyBear, WideVerifierMessages>::new(
            &trace_heights,
            setup::MINIMUM_TRACE_HEIGHT
        ),
        Err(EnsembleShapeError::ChannelWidth {
            channel: "fibonacci",
            ..
        })
    ));
    assert!(matches!(
        EnsembleKey::<_, Spec>::new(zk_test_config(7), setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleProvingError::Shape(
            EnsembleShapeError::ZeroKnowledge
        ))
    ));

    let excessive_interactions = [1usize << 30, setup::MINIMUM_TRACE_HEIGHT, 256];
    assert!(matches!(
        generated::Statement::<BabyBear>::new(&excessive_interactions, setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleShapeError::InteractionCountBound {
            interactions,
            field_order,
            ..
        }) if interactions >= field_order as u128
    ));
}

#[test]
fn generated_code_rejects_other_fields() {
    assert!(matches!(
        generated::Statement::<KoalaBear>::new(&[32, 32, 256], setup::MINIMUM_TRACE_HEIGHT),
        Err(EnsembleShapeError::FieldOrder { expected, actual })
            if expected == BabyBear::ORDER_U64 && actual == KoalaBear::ORDER_U64
    ));
    let public_values = [32, 5, 226].map(KoalaBear::from_u64);
    assert!(matches!(
        generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT),
        Err(WitnessGenerationError::FieldOrder { expected, actual })
            if expected == BabyBear::ORDER_U64 && actual == KoalaBear::ORDER_U64
    ));
}

#[test]
fn short_runs_are_padded_to_the_minimum_trace_height() {
    let mut key = setup::test_key(5);
    let public_values = vec![field(4), field(3), field(5)];
    let witness = generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted Rust witness generation failed");
    let traces = witness.into_traces().expect("invalid extracted traces");
    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    assert_eq!(
        trace_heights,
        vec![
            setup::MINIMUM_TRACE_HEIGHT,
            setup::MINIMUM_TRACE_HEIGHT,
            256
        ]
    );
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    let proof = key
        .prove(&statement, traces, &public_values)
        .expect("invalid proving shape");
    key.verify(&statement, &proof, &public_values)
        .expect("extracted Fibonacci AIR proof failed verification");
}

#[test]
fn witness_generation_rejects_preallocated_tables_below_the_minimum_height() {
    assert_eq!(
        generated::generate(&[field(32), field(5), field(226)], &[], 512).map(|_| ()),
        Err(WitnessGenerationError::PreallocatedHeight {
            component: "bytes",
            height: 256,
            minimum: 512,
        })
    );
}

#[test]
fn verifier_rejects_a_valid_proof_at_the_wrong_height() {
    let mut key = setup::test_key(11);
    let public_values = vec![field(32), field(5), field(226)];
    let expected = generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted Rust witness generation failed");
    let wrong = generated::generate(&public_values, &[], 64)
        .expect("wrong-height witness generation failed");

    let wrong_traces = wrong.into_traces().expect("invalid wrong-height traces");
    let wrong_heights = wrong_traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let wrong_statement =
        generated::Statement::<BabyBear>::new(&wrong_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid wrong-height AIR shape");
    let wrong_proof = key
        .prove(&wrong_statement, wrong_traces, &public_values)
        .expect("invalid wrong-height proving shape");
    key.verify(&wrong_statement, &wrong_proof, &public_values)
        .expect("the wrong-height proof must be otherwise valid");
    let altered_public_values = vec![field(32), field(6), field(226)];
    assert!(matches!(
        key.verify(&wrong_statement, &wrong_proof, &altered_public_values,),
        Err(EnsembleVerificationError::Proof(_))
    ));

    let expected_traces = expected.into_traces().expect("invalid expected traces");
    let expected_heights = expected_traces
        .iter()
        .map(Matrix::height)
        .collect::<Vec<_>>();
    let expected_statement =
        generated::Statement::<BabyBear>::new(&expected_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid expected AIR shape");
    assert!(matches!(
        key.verify(&expected_statement, &wrong_proof, &public_values),
        Err(EnsembleVerificationError::Shape(
            EnsembleShapeError::ProofDegreeBits { .. }
        ))
    ));
    let larger_minimum_height =
        generated::Statement::<BabyBear>::new(&wrong_heights, 64).expect("invalid AIR shape");
    assert!(matches!(
        key.verify(&larger_minimum_height, &wrong_proof, &public_values),
        Err(EnsembleVerificationError::Shape(
            EnsembleShapeError::KeyMinimumHeight {
                expected: setup::MINIMUM_TRACE_HEIGHT,
                actual: 64,
            }
        ))
    ));
}

/// Prove a tampered trace of the 32-step execution and assert that verification rejects it. The
/// prover checks constraints in debug builds, so such proofs exist only in release builds.
#[cfg(not(debug_assertions))]
fn assert_tampered_trace_rejected(
    seed: u64,
    tamper: impl FnOnce(&mut Vec<RowMajorMatrix<BabyBear>>),
) {
    let mut key = setup::test_key(seed);
    let public_values = vec![field(32), field(5), field(226)];
    let witness = generated::generate(&public_values, &[], setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted Rust witness generation failed");
    let mut traces = witness.into_traces().expect("invalid extracted traces");
    tamper(&mut traces);
    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    let proof = key
        .prove(&statement, traces, &public_values)
        .expect("invalid proving shape");
    assert!(matches!(
        key.verify(&statement, &proof, &public_values),
        Err(EnsembleVerificationError::Proof(_))
    ));
}

/// The `add8` carry occurs in no interaction, so changing it violates only the printed constraints.
#[cfg(not(debug_assertions))]
#[test]
fn verifier_rejects_a_violated_constraint() {
    assert_tampered_trace_rejected(13, |traces| {
        let add8 = &mut traces[1];
        assert_eq!(add8.width(), 5);
        add8.values[4] += BabyBear::ONE;
    });
}

/// The byte table has no constraints, so changing a multiplicity unbalances only the `bytes`
/// channel.
#[cfg(not(debug_assertions))]
#[test]
fn verifier_rejects_an_unbalanced_channel() {
    assert_tampered_trace_rejected(17, |traces| {
        traces[2].values[0] += BabyBear::ONE;
    });
}

type Spec = generated::Ensemble;

/// The Fibonacci statement with a wider message in the verifier's first interaction.
#[derive(Clone, Debug)]
struct WideVerifierMessages;

impl GeneratedAirSpec for WideVerifierMessages {
    const FIELD_ORDER: u64 = Spec::FIELD_ORDER;
    const PUBLIC_VALUES: usize = Spec::PUBLIC_VALUES;
    const WIDTHS: &'static [usize] = Spec::WIDTHS;
    const FIXED_COLUMNS: &'static [&'static [usize]] = Spec::FIXED_COLUMNS;
    const FIXED_HEIGHTS: &'static [usize] = Spec::FIXED_HEIGHTS;

    fn fixed_row<F: WitnessField>(component: usize, row: u64) -> Vec<F> {
        Spec::fixed_row(component, row)
    }

    fn constraints<E: PrimeCharacteristicRing + Clone>(component: usize, row: &[E]) -> Vec<E> {
        Spec::constraints(component, row)
    }

    fn interactions<E: PrimeCharacteristicRing + Clone>(
        component: usize,
        row: &[E],
    ) -> Vec<Interaction<E>> {
        Spec::interactions(component, row)
    }

    fn verifier_interactions<E: PrimeCharacteristicRing + Clone>(
        public_values: &[E],
    ) -> Vec<Interaction<E>> {
        let mut interactions = Spec::verifier_interactions(public_values);
        interactions[0].message.push(E::ZERO);
        interactions
    }
}

/// Traces generated for one public input, proven and verified under another: only the verifier
/// AIR's interactions differ, so the lookup argument must reject them, not only Fiat-Shamir. Proving
/// unbalanced traces panics in debug builds.
#[cfg(not(debug_assertions))]
#[test]
fn verifier_rejects_traces_of_other_public_values() {
    let mut key = setup::test_key(21);
    let honest = [field(32), field(5), field(226)];
    let claimed = [field(32), field(6), field(226)];
    let traces = generated::generate(&honest, &[], setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted Rust witness generation failed")
        .into_traces()
        .expect("invalid extracted traces");
    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    let proof = key
        .prove(&statement, traces, &claimed)
        .expect("invalid proving shape");
    assert!(matches!(
        key.verify(&statement, &proof, &claimed),
        Err(EnsembleVerificationError::Proof(_))
    ));
}

type HidingValMmcs = MerkleTreeHidingMmcs<
    <setup::Val as Field>::Packing,
    <setup::Val as Field>::Packing,
    setup::MyHash,
    setup::MyCompress,
    StdRng,
    2,
    8,
    4,
>;
type HidingChallengeMmcs = ExtensionMmcs<setup::Val, setup::Challenge, HidingValMmcs>;
type HidingPcs = HidingFriPcs<setup::Val, setup::Dft, HidingValMmcs, HidingChallengeMmcs, StdRng>;
type ZkConfig = StarkConfig<HidingPcs, setup::Challenge, setup::Challenger>;

/// A zero-knowledge configuration, which the backend rejects.
fn zk_test_config(seed: u64) -> ZkConfig {
    let mut rng = SmallRng::seed_from_u64(seed);
    let perm = setup::Perm::new_from_rng_128(&mut rng);
    let hash = setup::MyHash::new(perm.clone());
    let compress = setup::MyCompress::new(perm.clone());
    let val_mmcs = HidingValMmcs::new(hash, compress, 0, StdRng::seed_from_u64(seed));
    let challenge_mmcs = HidingChallengeMmcs::new(val_mmcs.clone());
    let fri = FriParameters::new_testing_zk(challenge_mmcs);
    let pcs = HidingPcs::new(
        setup::Dft::default(),
        val_mmcs,
        fri,
        4,
        StdRng::seed_from_u64(seed),
    );
    ZkConfig::new(pcs, setup::Challenger::new(perm))
}
