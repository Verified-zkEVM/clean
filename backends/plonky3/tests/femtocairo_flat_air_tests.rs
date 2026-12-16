extern crate alloc;

mod common;

#[allow(dead_code, unused_parens)]
mod generated {
    include!("generated/femtocairo_flat_air.rs");
}

use clean_backend::witness_generation::{Interaction, WitnessField};
use clean_backend::{EnsembleVerificationError, GeneratedAirSpec, GeneratedEnsemble};
use common::{setup, zk};
use p3_baby_bear::BabyBear;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;

fn field(value: u64) -> BabyBear {
    BabyBear::from_u64(value)
}

/// The public input: the program starts at `pc = ap = fp = 0`, and halts with `ap = fp = 0`.
fn public_values() -> Vec<BabyBear> {
    vec![field(0); 5]
}

/// The prover's memory values, the private input of FemtoCairo witness generation.
fn memory(values: [u64; 8]) -> Vec<BabyBear> {
    let mut memory = values.into_iter().map(field).collect::<Vec<_>>();
    memory.resize(Spec::FIXED_HEIGHTS[MEMORY], field(0));
    memory
}

#[test]
fn extracted_femtocairo_witness_uses_committed_memory_data() {
    let memory_values = memory([0, 5, 3, 7, 2, 10, 0, 0]);
    let witness = generated::generate(
        &public_values(),
        &memory_values,
        setup::MINIMUM_TRACE_HEIGHT,
    )
    .expect("extracted FemtoCairo witness generation failed");

    assert_eq!(
        witness.tables.iter().map(Vec::len).collect::<Vec<_>>(),
        vec![8, 32, 32]
    );
    assert_eq!(witness.tables[1][5][0], field(5));
    assert_eq!(witness.tables[1][5][1], field(10));
    assert!(witness.tables[1][5][2].as_canonical_u64() > 0);
}

#[test]
fn extracted_femtocairo_accepts_runtime_private_memories() {
    let public_values = public_values();
    let first = memory([0, 5, 3, 7, 2, 10, 0, 0]);
    let second = memory([0, 5, 3, 7, 2, 10, 0, 99]);

    let first_witness = generated::generate(&public_values, &first, setup::MINIMUM_TRACE_HEIGHT)
        .expect("first runtime memory should generate a witness");
    let second_witness = generated::generate(&public_values, &second, setup::MINIMUM_TRACE_HEIGHT)
        .expect("second runtime memory should generate a witness");
    assert_eq!(first_witness.tables[1][7][1], field(0));
    assert_eq!(second_witness.tables[1][7][1], field(99));

    let mut key = setup::test_key(13);
    let traces = second_witness
        .into_traces()
        .expect("second runtime memory produced invalid traces");
    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    let proof = key
        .prove(&statement, traces, &public_values)
        .expect("second runtime memory produced an invalid proving shape");
    key.verify(&statement, &proof, &public_values)
        .expect("proof with the second runtime memory failed verification");
}

#[test]
fn extracted_femtocairo_air_proves_and_verifies() {
    let mut key = setup::test_key(7);
    let public_values = public_values();
    let memory_values = memory([0, 5, 3, 7, 2, 10, 0, 0]);
    let witness = generated::generate(&public_values, &memory_values, setup::MINIMUM_TRACE_HEIGHT)
        .expect("extracted FemtoCairo witness generation failed");
    let traces = witness.into_traces().expect("invalid extracted traces");

    assert_eq!(
        traces.iter().map(Matrix::height).collect::<Vec<_>>(),
        vec![8, 32, 32]
    );
    assert_eq!(
        traces.iter().map(Matrix::width).collect::<Vec<_>>(),
        vec![34, 2, 1]
    );

    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();
    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    let proof = key
        .prove(&statement, traces, &public_values)
        .expect("invalid proving shape");
    key.verify(&statement, &proof, &public_values)
        .expect("extracted FemtoCairo AIR proof failed verification");
}

type Spec = generated::Ensemble;

const MEMORY: usize = 1;

/// The FemtoCairo statement with rows 1 and 2 of the memory address table swapped.
#[derive(Clone, Debug)]
struct PermutedMemoryAddresses;

impl GeneratedAirSpec for PermutedMemoryAddresses {
    const FIELD_ORDER: u64 = Spec::FIELD_ORDER;
    const PUBLIC_VALUES: usize = Spec::PUBLIC_VALUES;
    const WIDTHS: &'static [usize] = Spec::WIDTHS;
    const FIXED_COLUMNS: &'static [&'static [usize]] = Spec::FIXED_COLUMNS;
    const FIXED_HEIGHTS: &'static [usize] = Spec::FIXED_HEIGHTS;

    fn fixed_row<F: WitnessField>(component: usize, row: u64) -> Vec<F> {
        let row = match (component, row) {
            (MEMORY, 1) => 2,
            (MEMORY, 2) => 1,
            _ => row,
        };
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
        Spec::verifier_interactions(public_values)
    }
}

/// Memory is indexed: permuting (address, value) rows keeps every channel balanced and every
/// constraint satisfied, but needs a different address table, which the verifier fixes.
#[test]
fn verifier_rejects_permuted_memory() {
    let mut permuted_key = setup::test_key(19);
    let key = setup::test_key(19);
    let public_values = public_values();
    let witness = generated::generate(
        &public_values,
        &memory([0, 5, 3, 7, 2, 10, 0, 0]),
        setup::MINIMUM_TRACE_HEIGHT,
    )
    .expect("extracted FemtoCairo witness generation failed");
    let mut traces = witness.into_traces().expect("invalid extracted traces");
    let memory_trace = &mut traces[MEMORY];
    let width = memory_trace.width();
    for column in 0..width {
        memory_trace.values.swap(width + column, 2 * width + column);
    }
    let trace_heights = traces.iter().map(Matrix::height).collect::<Vec<_>>();

    let permuted = GeneratedEnsemble::<BabyBear, PermutedMemoryAddresses>::new(
        &trace_heights,
        setup::MINIMUM_TRACE_HEIGHT,
    )
    .expect("invalid permuted AIR shape");
    let proof = permuted_key
        .prove(&permuted, traces, &public_values)
        .expect("invalid proving shape");
    permuted_key
        .verify(&permuted, &proof, &public_values)
        .expect("the permuted-memory proof must be valid for the permuted address table");

    let statement =
        generated::Statement::<BabyBear>::new(&trace_heights, setup::MINIMUM_TRACE_HEIGHT)
            .expect("invalid generated AIR shape");
    assert!(matches!(
        key.verify(&statement, &proof, &public_values),
        Err(EnsembleVerificationError::Proof(_))
    ));
}

#[test]
fn zk_proofs_randomize_private_memory_and_bind_fixed_addresses() {
    let mut prover = zk::key();
    let mut verifier = zk::key();
    let public = public_values();
    let statement = generated::Statement::new(&[32, 32, 32], zk::MINIMUM_TRACE_HEIGHT).unwrap();
    let private = memory([0, 5, 3, 7, 2, 10, 0, 99]);
    let traces = generated::generate(&public, &private, zk::MINIMUM_TRACE_HEIGHT)
        .unwrap()
        .into_traces()
        .unwrap();
    let first = prover.prove(&statement, traces.clone(), &public).unwrap();
    let second = prover.prove(&statement, traces.clone(), &public).unwrap();
    let independent = verifier.prove(&statement, traces, &public).unwrap();
    for proof in [&first, &second] {
        verifier.verify(&statement, proof, &public).unwrap();
    }
    prover.verify(&statement, &independent, &public).unwrap();
    assert!(first.commitments.random.is_some());
    assert_ne!(first.commitments.main, second.commitments.main);
    assert_ne!(first.commitments.main, independent.commitments.main);

    let permuted = GeneratedEnsemble::<BabyBear, PermutedMemoryAddresses>::new(
        &[32, 32, 32],
        zk::MINIMUM_TRACE_HEIGHT,
    )
    .unwrap();
    assert!(matches!(
        zk::key().verify(&permuted, &first, &public),
        Err(EnsembleVerificationError::Proof(_))
    ));
}
