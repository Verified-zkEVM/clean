# Clean Plonky3 backend

This crate proves channel-based Clean AIR ensembles with Plonky3.

1. Lean lowers a `Clean.Air.Flat.Ensemble` into a backend-agnostic extraction program (`Clean/Backends/Program.lean`). Lowering validates the ensemble and resolves everything the printer would otherwise have to compute.
2. `Clean/Backends/Plonky3/Print.lean` prints the program mechanically, one constructor at a time: a Rust module per component with its shape, witness and fixed-column programs, constraints, and interactions, followed by a `clean_backend::ensemble!` invocation. Constraints and interactions are printed once, generic over the ring of values, and read a complete row, with the fixed columns at their input cells. Component modules import what they use, so ensembles with the same component can share its module, each assembling the shared modules with its own verifier module and `ensemble!` invocation. The printer is part of the trusted computing base.
3. The `ensemble!` macro (`src/ensemble_macro.rs`) implements the crate's witness generation and AIR traits on top of the component modules.
4. `src/witness_generation.rs` runs the generated channel worklist and constructs all component traces without invoking Lean, building preallocated rows from the generated row functions. Each demand-generated component supplies the input of its padding rows; the worklist completes them and balances any interactions they create until every trace has a power-of-two height. Traces are also padded to the minimum height the caller passes to `generate`, the smallest that the prover's FRI parameters accept; preallocated components, whose height is fixed, must have at least that many rows. A demand-generated component without rows keeps height zero: the statement accepts that height for demand-generated components only, and proving and verification leave such components out of the Plonky3 batch.
5. `src/generated_air.rs` supplies the shared Plonky3 `Air` implementation, builds fixed traces from the generated fixed-row functions, places them at their input columns of each row, and pushes the generated channel interactions to Plonky3's LogUp buses, one bus per channel name. Lean ensembles have unique channel names and declare every channel they use, so balancing each name balances each channel.
6. `src/ensemble_prover.rs` proves or verifies an opaque generated statement containing every component AIR exactly once in canonical order, followed by a verifier AIR. The verifier AIR makes the verifier's interactions on its first row, selected by a fixed column, from the public input, which are its public values. Its trace has no other content, and the minimum trace height that the statement is constructed with, the smallest that the proof configuration accepts, so verification cost doesn't depend on the prover's trace heights. Proving and verification go through an `EnsembleKey`, set up once for a proof configuration and its minimum trace height: it commits to the fixed columns, and computes the lookups of the AIRs whose height the program fixes, so that each statement only adds the lookups of its demand-generated components.

Statement construction binds component trace heights, exact fixed heights, and the complete component inventory. It also checks the interaction-count bound of Clean's LogUp balance check for every channel, `verifier interactions + Σ(trace height × interactions per row) < field order`, before proving or verification, like Clean's `Ensemble.interactionsFit`. The ensemble must be proven sound under that check, `Balance.logUp`. It balances sums of field multiplicities, a push counting its multiplicity and a pull its negation, so every interaction is a provided LogUp count, and the bound replaces Plonky3's multiplicity height check. Every channel must have one message width. Individual component AIRs cannot be assembled through the public API.

The Fibonacci example is documented in [`Clean/Examples/FibonacciVm/README.md`](../../Clean/Examples/FibonacciVm/README.md). The generated artifacts live in `tests/generated/` and are included by their corresponding Rust tests.

Regenerate the artifacts from the repository root. CI regenerates all of them and fails if the checked-in files differ:

```bash
lake exe export_fibonacci_ensemble_rust \
  | rustfmt --edition 2021 --emit stdout \
  > backends/plonky3/tests/generated/fibonacci_ensemble.rs
lake exe export_femtocairo_flat_air_rust \
  | rustfmt --edition 2021 --emit stdout \
  > backends/plonky3/tests/generated/femtocairo_flat_air.rs
lake exe export_opcode_vm_rust \
  | rustfmt --edition 2021 --emit stdout \
  > backends/plonky3/tests/generated/opcode_vm.rs
lake exe export_witness_ir_reference_rust \
  | rustfmt --edition 2021 --emit stdout \
  > backends/plonky3/tests/generated/witness_ir_reference.rs
lake exe export_differential_rust \
  | rustfmt --edition 2021 --emit stdout \
  > backends/plonky3/tests/generated/differential.rs
```

Run the generated witness and end-to-end proof tests:

```bash
cargo test --locked --release --manifest-path backends/plonky3/Cargo.toml \
  --test fibonacci_ensemble_tests -- --nocapture
cargo test --locked --release --manifest-path backends/plonky3/Cargo.toml \
  --test femtocairo_flat_air_tests -- --nocapture
cargo test --locked --release --manifest-path backends/plonky3/Cargo.toml \
  --test opcode_vm_tests
cargo test --locked --release --manifest-path backends/plonky3/Cargo.toml \
  --test witness_ir_reference_tests
cargo test --locked --release --manifest-path backends/plonky3/Cargo.toml \
  --test differential_tests
```

`witness_ir_reference_tests` checks the printed witness IR against Lean's semantics. Its cases (`Clean/Backends/Plonky3/Test/Reference.lean`) cover every witness IR constructor with wrapping, out-of-range, and division-by-zero edge cases. `differential_tests` checks the printed AIRs and witness generators of the examples against Lean (`Clean/Backends/Plonky3/Test/Differential.lean`): constraints and interactions on pseudo-random rows, every fixed row, verifier interactions on pseudo-random public inputs, and the generated traces.

The largest test generates, proves, and verifies a 4,096-step Fibonacci execution and reports witness generation, proving, verification, trace dimensions, and serialized proof size.

The generated ensemble path takes the public input and the flattened private input of the ensemble. The ensemble declares named hint tables as views of the private input, and the generated program builds them for the row programs and `row_of` of preallocated components, the guards of demand components, and the witness programs of all rows to read, exactly as Lean's `prepareHint` does. Clean's `ProverData` is derived from the final component rows. Witness programs may only read cells of preallocated components that channel balancing and padding don't change; extraction rejects other reads.

## Zero-knowledge proofs

Use `EnsembleKey::new_zk` with a hiding PCS on both sides. The statement exposes the public inputs, the fixed columns, the padded height of every component and which components are empty. These heights can reveal information about execution, such as which opcodes ran. The prover and verifier agree on the statement and configuration independently.

```rust
let make_key = || {
    EnsembleKey::<_, generated::Ensemble>::new_zk(config, rand::make_rng(), minimum_height)
        .expect("invalid hiding configuration")
};
let mut prover = make_key();
let verifier = make_key();
let proof = prover.prove(&statement, traces, &public_values).expect("proving failed");
verifier.verify(&statement, &proof, &public_values).expect("invalid proof");
```

The configuration function must keep the public parameters constant and derive all hiding randomness from its RNG argument. Clean calls it once with a public, reproducible seed to commit the fixed columns and once with the caller's private RNG for proving. Supply fresh, unpredictable randomness for each key. The key can prove multiple statements. Each proof draws fresh masks and salts.

Both parties must reproduce the same fixed-column salts. The example uses `StdRng`, whose output can vary across platforms and library versions. For interoperable keys, agree on a reproducible RNG algorithm and the exact procedure for deriving the salts.

See [the test configuration](tests/common/zk.rs) for `HidingFriPcs` with hiding Merkle trees for both base and extension fields. The example uses test-only security parameters. Choose the field, FRI parameters and Merkle salt entropy for the application's security target.

Each AIR's LogUp terminal depends on its private channel messages and multiplicities. Plonky3 masks these sums with random offsets that cancel across the batch. The masking is statistical. The mask challenge is uniform in the extension field `EF`. With probability `1 / |EF|` it is zero, so the offsets have no effect. This bound covers only the terminal mask.

Pass the same minimum height to witness generation, statement construction and key setup. For hiding FRI, allow at least `2 * (num_queries + 2 * extension_degree)` rows for openings at two points, rounded up to a power of two, and satisfy the FRI folding bound. With two queries and extension degree four, the examples need 32 rows. Preallocated tables must already meet this minimum. Use the actual padded row counts in the statement. Plonky3 doubles the domain for blinding internally.
