# Verified optimized Poseidon circuits

`Clean.Circomlib.Poseidon` implements the optimized circomlib Poseidon
schedule parameterized over an arbitrary prime field `{p : ℕ} [Fact p.Prime]`
(covering both the BN254 and BLS12-381 scalar fields). The circuit is verified
once for a symbolic prime and state width and then specialized through
parameter bundles.

The implementation follows six phases:

1. initialize the state with capacity element zero and apply the initial ARK;
2. apply three dense full rounds using `M`;
3. apply the transition full round using `P`;
4. apply every optimized sparse partial round using `S`;
5. apply three more dense full rounds using `M`;
6. apply the final full S-box layer and compute output coordinate zero with
   `MixLast`.

## Generic specification

`Specs.PoseidonOptimized.Params p t` contains the round count and indexed
constant tables for prime `p` and state width `t`:

```lean
structure Params (p t : ℕ) where
  nPartial : ℕ
  C : Vector ℕ (8 * t + nPartial)
  M : Vector (Vector ℕ t) t
  P : Vector (Vector ℕ t) t
  S : Vector ℕ (nPartial * (2 * t - 1))
  two_le_width : 2 ≤ t
  nPartial_pos : 0 < nPartial := by decide
```

Indexing `Params` by `p` prevents mixing curve-specific constant tables across
fields at compile time (e.g. `Params BN254_PRIME t` vs `Params BLS12_381_PRIME t`).
The vector lengths encode the constant-index bounds used by the proof. The
pure function

```lean
Specs.PoseidonOptimized.poseidon (params : Params p t) : Vector (ZMod p) (t - 1) → ZMod p
```

is the semantic specification of the circuit. Parameter bundles exist for
every supported state width from 2 through 17 on both curves:

- **BN254**: `Specs.PoseidonOptimized.params_t2` through `params_t17`
  (`R_F = 8`, `R_P = [56, 57, 56, 60, 60, 63, 64, 63, 60, 66, 60, 65, 70, 60, 64, 68]`),
  matching iden3/circomlib commit `35e54ea21da3e8762557234298dbb553c175ea8d`.
- **BLS12-381**: `Specs.PoseidonOptimized.BLS12_381.params_t2` through `params_t17`
  (`R_F = 8`, `R_P = [56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]`),
  matching the official HadesHash Grain-LFSR specification (`generate_params_poseidon.sage`,
  128-bit security, `fieldSize = 255`, `alpha = 5`, zero initial capacity `[0, inputs...]`).

Both constant tables are deterministically generated during Lean elaboration
via `poseidon_parameters%` (`Clean/Specs/PoseidonConstants.lean` for BN254 and
`Clean/Specs/PoseidonConstantsBLS12_381.lean` for BLS12-381). The generated
definitions retain the same statically sized vector types and public names.

## Verified circuit boundaries

The implementation is divided into reusable `FormalCircuit`s:

| Circuit | Semantic role |
| --- | --- |
| `InitialArk.circuit` | Build `[0, inputs...]` and add the initial constants |
| `Sigma.circuit` | Compute `x^5` |
| `Mix.circuit` | Apply an arbitrary dense matrix |
| `MixS.circuit` | Apply one optimized sparse matrix |
| `MixLast.circuit` | Compute coordinate zero of the final dense mix |
| `FullRound.circuit` | Full S-box, ARK, and dense mix |
| `PartialRound.circuit` | First-coordinate S-box and ARK, then sparse mix |
| `ApplyFullRounds.circuit` | Fold any number of dense rounds |
| `ApplyPartialRounds.circuit` | Fold any valid range of sparse rounds |
| `FinalRound.circuit` | Full S-box followed by `MixLast` |

Parents call these bundled circuits as subcircuits and consume their semantic
specifications. The top-level proof does not unfold child operation traces.

## Generic top-level circuit

`Clean.Circomlib.Poseidon.Generic` exposes:

```lean
Circomlib.Poseidon.circuit {p t : ℕ} [Fact p.Prime] (params : Params p t) :
  FormalCircuit (F p) (fields (t - 1)) field
```

Its specification is:

```lean
output = Specs.PoseidonOptimized.poseidon params input
```

One soundness proof and one completeness proof cover every well-typed
parameter bundle. The generic local witness count is

```text
32 * t + params.nPartial * (t + 4) + 1
```

## One-input usage in tests and demos

The one-input case uses the same generic vector interface as every other
arity. Select `params_t2` (state width 2) and pass a length-one vector:

```lean
(Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2).main #v[input]
```

The former scalar `Poseidon1.circuit` compatibility wrapper has been removed.
`Clean/Examples/WasmDemo.lean` and `Clean/Backends/Circom/TestWasmCompile.lean`
call the generic circuit directly. The demo computes its Lean ground truth
using `Specs.PoseidonOptimized.poseidon params_t2 #v[input]`.

At state width 2, the generic circuit has 401 local witnesses and returns the
output at local offset 400. The demo and backend test elaborate its operations
at offset 1, so the output is circuit variable 401. `MixLast` omits the unused
second coordinate of the final dense mix.

## Arity-specific instances

The instances for input arities 2 through 16 are direct aliases of the generic circuit because their
public inputs already use the generic vector representation. The first two
are:

```lean
Poseidon2.circuit : FormalCircuit F (fields 2) field
Poseidon3.circuit : FormalCircuit F (fields 3) field
```

The same pattern continues through:

```lean
Poseidon16.circuit : FormalCircuit F (fields 16) field
```

`PoseidonN.circuit` specializes `Circomlib.Poseidon.circuit` with
`params_t(N+1)`. No arity-specific soundness or completeness proof is needed.
For example, the generic witness-count formula gives 496 local witnesses for
BN254 `Poseidon2` (`R_P = 57`) and 577 for BN254 `Poseidon3` (`R_P = 56`).

BLS12-381 aliases are provided under `Circomlib.Poseidon.BLS12_381`:

```lean
Circomlib.Poseidon.BLS12_381.Poseidon1.circuit  : FormalCircuit F_BLS12_381 (fields 1) field
Circomlib.Poseidon.BLS12_381.Poseidon2.circuit  : FormalCircuit F_BLS12_381 (fields 2) field
...
Circomlib.Poseidon.BLS12_381.Poseidon16.circuit : FormalCircuit F_BLS12_381 (fields 16) field
```

For example, BLS12-381 `Poseidon2` (`t = 3`, `R_P = 56`) has 489 local
witnesses (output at local offset 488, circuit variable 490 at input offset 2).

## BLS12-381 parameter provenance

The BLS12-381 parameter set follows the standard HadesHash / Circom convention
for the BLS12-381 scalar field:

- **Prime modulus**: `r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001`
  (`CompPoly.Fields.BLS12_381.scalarFieldSize`, 255-bit prime with Pratt certificate proof).
- **Grain-LFSR parameters**: `field = 1` (prime field), `sbox = 0` (`x^alpha`),
  `fieldSize = 255`, `alpha = 5`, `R_F = 8`, 128-bit security level.
- **Partial rounds `R_P`** (for `t = 2..17`):
  `[56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]`,
  computed identically by both HadesHash `generate_params_poseidon.sage` and
  `calc_round_numbers.py`.
- **Sponge layout**: initial state `[0, in_0, ..., in_{t-2}]` (zero capacity),
  output `state[0]`.
- **Upstream verification**: all 11,650 base round constants and MDS matrix
  entries across widths `t = 2..17` match both
  `jmagan/poseidon-bls12381` (commit `3c9cbf9a466721ebd2f8d19286a5f5a67b7574a0`)
  and `jmagan/poseidon-bls12381-circom`
  (`circuits/poseidon255_constants.circom`, commit
  `d4f60a7ee906aa2aa06179d6a3d2b7a8dbb2b36e`, SHA-256
  `77aa69beaffe8686bae8cc022bc414203a81879c3aeac83247b8e94fa6657396`)
  bit-for-bit. The optimized C/M/P/S transformation preserves exact permutation
  equivalence across all 16 widths, matching the upstream `poseidon2([1, 2])`
  vector `0x3fb8310b0e962b75bffec5f9cfcbf3f965a7b1d2dcac8d95ccb13d434e08e5fa`
  and verified for `[1, ..., n]` across all 16 arities in
  `Clean/Specs/PoseidonReferenceVectorsBLS12_381.lean`.

## Guarantees and regression coverage

Lean proves:

- soundness: every satisfying assignment produces the generic optimized
  Poseidon result;
- completeness: the honest witness generator satisfies every constraint;
- the same results for the arity-specific aliases.

Compile-time vectors compare the optimized specification with the independent
non-optimized Poseidon specification for widths 2, 3, and 4 (and width 6 on
BLS12-381, covering both the `R_P = 56` and `R_P = 57` partial-round buckets). For every new
input arity 4 through 16, `PoseidonReferenceVectors.lean` checks the input
`[1, 2, ..., n]` against an output generated by both the reference and
optimized implementations from iden3/circomlibjs commit
`48b3ab37013c5ed21e9ff8a80a5b010795c97094`. The WASM demo also exports the
generic circuit specialized to one input as WASM and R1CS, using the output
position stated above.

Useful verification commands:

```bash
lake build Clean.Circomlib.Poseidon
lake build Clean.Specs.PoseidonReferenceVectors
lake build Clean.Specs.PoseidonReferenceVectorsBLS12_381
lake build Clean.Examples.WasmDemo
lake build Clean.Backends.Circom.TestWasmCompile
```

The constants are produced by `PoseidonParameterGeneration.lean` from the
Grain-LFSR, Cauchy MDS construction, constant compression, and sparse-matrix
factorization. `PoseidonParameterElaboration.lean` runs that executable Lean
generator once per width while compiling `PoseidonConstants.lean` (BN254) and
`PoseidonConstantsBLS12_381.lean` (BLS12-381), and emits ordinary typed vector
terms. Downstream modules therefore consume constants, not computations that
regenerate them on every use.

This arrangement replaces the former 1.69 MB literal source file. Before the
literals were removed, Lean checked all 24,060 generated BN254 C/M/P/S values
for exact equality with that table, and an independent Python implementation
checked the same values against `poseidon_constants.circom` from circomlib
commit `35e54ea21da3e8762557234298dbb553c175ea8d` (source SHA-256
`94c9e4b5ea891ab4d1ba626f1d719f8c661014d9b628f6096c803f75f39e3eee`). The same
Python audit also checks all 22,084 generated BLS12-381 C/M/P/S values against
pinned digests (combined SHA-256
`aa078a183653ae6ba043c7b4d12af9e13371b7e7a97a754de5b7cdb98351cff6`):

```bash
python3 scripts/reproduce_poseidon_constants.py --trials 1
```

This offline command needs only Python's standard library. It regenerates all
BN254 and BLS12-381 values, checks the pinned digests, and reports separate
base generation, optimization, and total timings. Normal Lean builds are also
deterministic and offline; neither path downloads external repositories.

For a full value-by-value audit against a local copy of the pinned upstream
sources, run:

```bash
python3 scripts/reproduce_poseidon_constants.py \
  --curve bn254 --source /path/to/circomlib/circuits/poseidon_constants.circom --trials 1

python3 scripts/reproduce_poseidon_constants.py \
  --curve bls12-381 --source /path/to/poseidon-bls12381-circom/circuits/poseidon255_constants.circom --trials 1
```

The script rejects a source file whose SHA-256 differs from the pinned source.
Reference vectors have a separate optional upstream audit:

```bash
node scripts/generate_poseidon_vectors.mjs \
  --circomlibjs /path/to/circomlibjs --check
```

The correspondence with the external circomlib source is an audited regression
check rather than a theorem about that external file. Soundness and
completeness of the circuit relative to the generated Lean specification remain
fully proved in Lean.
