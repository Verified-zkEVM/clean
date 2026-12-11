# Clean Circom / WASM Backend

A compiler written in Lean that turns [Clean](https://github.com/Verified-zkEVM/clean) circuits into standalone artifacts the [snarkjs](https://github.com/iden3/snarkjs) toolchain can consume directly:

- **Binary WASM witness-generation modules** implementing the [Circom 2 witness-calculator ABI](https://github.com/iden3/circom_runtime/blob/master/js/witness_calculator.js) — `snarkjs wtns calculate circuit.wasm input.json witness.wtns` works out of the box.
- **R1CS constraint files** in two formats: a pretty-printed JSON object, and the binary `.r1cs` format consumed directly by `snarkjs r1cs info`, `wtns check`, `groth16 setup`, and the other `r1cs` subcommands.

Because the compiler itself is written in Lean, every output is built from the same formal definitions the rest of Clean's verification machinery uses, and the end-to-end test harness checks generated witnesses and proofs against Lean ground truth.

## What it has to offer

- **Circom 2 ABI compatibility**: the emitted module exports the full witness-calculator interface (`init`, `witness`, `getWitness`, `setInputSignal`, ...), with runtime bounds checks on `setInputSignal` / `getWitness` and canonical mod-`p` input reduction, so it drops into the standard snarkjs flow without wrappers.
- **Public & private inputs (`nPubInputs` / `nPrvInputs`)**: supports partitioning circuit inputs into public and private inputs in both WASM witness generation and JSON/binary `.r1cs`, following the standard Circom 2 signal layout (`0` = constant 1, outputs, public inputs, private inputs, remaining witnesses, intermediates).
- **Soundness-enforcing `TopLevelCircuit` API**: `TopLevel.lean` defines `TopLevelCircuit F PubInput PrvInput Output` with an explicit `(PubInput, PrvInput)` boundary — `soundness` may only assume `PublicAssumptions` on `PubInput` (never on `PrvInput`), while honest-prover preconditions on private inputs belong in `ProverAssumptions`. Dot-notation methods (`top.compile`, `top.toWasm`, `top.toR1CS`, `top.toR1CSBin`, `top.toR1CSJson`) derive `fieldPrime`, `numWords`, `numInputs`, `numPrvInputs := size PrvInput`, and `outputVarIdx` directly from the Lean types and `ElaboratedCircuit`.
- **Scalable, memory-backed WASM lowering**: modeled after Circom's WASM witness generator, all signals and per-op let-steps live in WASM linear memory and large circuits are chunked across helper functions with a constant `2·numWords + 3` WASM locals and 0 parameters per function (tested on 16K 4-limb BN254 witnesses and full `SHA256.CompressBlock`).
- **Certified R1CS `--O1` / `--O2` optimization & wire compaction**: symbolic product absorption and O(M) deduplication at `--O0`, certified linear elimination (`--O1`) and sparse Gaussian elimination with Markowitz pivot scoring (`--O2`), and certified wire compaction (`compactWires`) that keeps `.r1cs` Section 3 (`wire2label`) and the WASM `$getWitness` indirection table in sync — hitting exact Circom `--O2` constraint and wire parity on Poseidon1 (`213` constraints / `215` wires) and Poseidon2 (`240` constraints / `243` wires).
- **Formally verified export soundness & completeness**: end-to-end Lean theorems (`R1CSSemantics.lean`, `R1CSSoundness.lean`) prove that any witness satisfying `CompiledConstraints.constraints` (at `--O0`/`--O1`/`--O2` with wire compaction) satisfies the `TopLevelCircuit`'s semantic `Spec` assuming only `PublicAssumptions`, and that pulling back an `.O0` witness through `wireToLabel` satisfies the compacted constraints.
- **Multiprecision field arithmetic**: CIOS Montgomery multiplication for primes up to arbitrary width (including 254-bit BN254 and 255-bit BLS12-381 at `numWords = 4`, `n8 = 32`, `n32 = 8`), checked end-to-end against Lean ground truth and integer modular arithmetic; single-word fast path for primes ≤ 2³².
- **Never silently wrong**: the compiler is total: every unsupported instruction, unknown label, mismatched field prime, invalid input/output index, or `native` witness fails at *compile time* with a descriptive `Except String` error instead of emitting a broken module.
- **No runtime dependencies**: the output is a self-contained binary `.wasm` file plus `.r1cs`/`.json` constraint files; no Lean runtime or WASI needed.

## Architecture

Both backends share a single layout-planning and flattening pass over the circuit's operations:

```
TopLevelCircuit (F p) PubInput PrvInput Output (TopLevel.lean)
        │  derives p, numWords, numInputs, numPrvInputs = size PrvInput, outputVarIdx
        ▼
Clean circuit operations (List (Operation F))   [optional: FormalCircuit.simplify]
        │  prepareCircuitPlanFromFlat (Operations.toFlat + O(1) varToSignal table)
        ▼
List (FlatOperation F)
        ├──► R1CS.lean ──► Optimize.lean (--O1/--O2 + compactWires) ──► .r1cs / JSON
        │                       │ optional wireToLabel table
        └──► Compile.lean ◄─────┘ ──► Ast.lean ──► Binary.lean ──► .wasm
```

| File                 | Role                                                                                              |
| -------------------- | ------------------------------------------------------------------------------------------------- |
| `TopLevel.lean`      | `TopLevelCircuit` boundary, dot-notation compilation API, and `of*` gadget wrappers               |
| `Compile.lean`       | Shared layout planner, absorbing quadratic lowering, memory-backed chunked WASM codegen, ABI      |
| `Ast.lean`           | Typed WASM AST (instructions, functions, modules)                                                 |
| `Binary.lean`        | LEB128/binary encoding of the AST into a `.wasm` byte array, with validation errors               |
| `R1CS.lean`          | Quadratic-constraint extraction, O(M) dedup, JSON serialization, binary `.r1cs` encoding          |
| `Optimize.lean`      | Certified `--O1`/`--O2` sparse Gaussian elimination (`optimizeConstraints`) & `compactWires`      |
| `R1CSSemantics.lean` | Formal R1CS semantics (`Sat`, `Equisat`, `RenumberEquisat`, renumbering, dedup)                   |
| `R1CSSoundness.lean` | End-to-end export soundness, completeness, `--O1`/`--O2` equisatisfiability, & witness pullback   |

### Linear Memory & Chunked WASM Lowering

Following Circom's WASM strategy, the emitted module stores all circuit state in linear memory rather than WASM locals:

```
Byte offset                                      Contents
─────────────────────────────────────────────────────────────────────────────────────
0 .. 3                                           computedFlag (i32: 0 or 1)
4 .. 4 + abiN32 * 4 - 1                          Shared RW memory (SRWM, abiN32 × i32)
signalBase .. stepBase - 1                       Signal array (8-byte aligned, totalSignals × signalBytes)
stepBase .. inputTableBase - 1                   Reusable let-step frame (maxSteps × signalBytes)
inputTableBase .. wireTableBase - 1              Optional lenient-mode input address table
wireTableBase .. memNeeded - 1                   Optional compacted wire→origSignal table (`u32` each)
```

- **Constant locals per function**: every compute chunk uses 0 parameters and `2·numWords + 3` locals (`2·numWords` expression scratch, 1 `listGet` index, 1 `mapRange` loop index, 1 `mapRange` output pointer — 11 locals for BN254/BLS12-381). Every intermediate chunk uses 0 parameters and `numWords` locals. `$getWitness` and `$witness` use 0 extra locals and delegate to a shared `$runWitness` helper.
- **Function chunking**: witness ops and intermediate assertions are split across `$compute_0`, `$compute_1`, … and `$computeIntermediates_0`, `$computeIntermediates_1`, … whenever a chunk exceeds 8,192 instructions, keeping every function body small for fast V8 JIT compilation.
- **In-place Montgomery conversion**: for multi-word primes (`numWords > 1`), `$runWitness` runs a single compact WASM loop (`$toMontAt`) to convert inputs to Montgomery form at entry, keeps all signals in Montgomery form during witness and intermediate computation without per-read conversions, and runs one loop (`$fromMontAt`) to convert all signals back to normal form at exit.
- **Compact IR lowering**: contiguous `mapRange` compiles to a real WASM `loop` (O(1) code size); `bitsOf` writes `0` or `mont(1)` directly without per-bit `$fmul` calls; strict input dispatch (`getInputSignalSize` / `setInputSignal`) uses flat `if`/branch sequences with constant control depth (≤ 2).

## Quick start

### Defining a `TopLevelCircuit` (recommended)

The idiomatic way to build a deployable Circom/R1CS circuit is to define a `TopLevelCircuit` directly with an explicit `(PubInput, PrvInput)` boundary and compile via dot notation:

```lean
import Clean.Backends.Circom.TopLevel
import Clean.Circomlib.Poseidon
open Clean Backends.Circom

/-- BN254 Poseidon2 with 1 public input and 1 private input (`public.json` excludes `priv`). -/
def poseidon2Private : TopLevelCircuit Specs.Poseidon.F field field field where
  main := fun (pub, prv) =>
    Circomlib.Poseidon.Poseidon2.circuit #v[pub, prv]
  Spec := fun pub prv out =>
    out = Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.params_t3 #v[pub, prv]
  soundness := by
    circuit_proof_start [Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit,
      Circomlib.Poseidon.Spec]
    subst h_input
    exact h_holds
  completeness := by
    circuit_proof_start [Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit]

-- Automatically derives BN254_PRIME, numWords = 4, nPubInputs = 1, nPrvInputs = 1,
-- and the output variable index from the types and ElaboratedCircuit.
-- Pass `optLevel := .O2` for certified Circom `--O2` optimization + wire compaction (240 constraints / 243 wires).
def compiled : Except String (CompiledCircuit Specs.Poseidon.F) :=
  poseidon2Private.compile { inputNames := ["pub", "priv"], optLevel := .O2 }
```

For quick tests or wrapping an existing gadget directly, convenience constructors live under `TopLevelCircuit`:

```lean
-- All-public Poseidon1 (`PublicAssumptions := c.Assumptions`, zero extra proof):
def poseidon1 : Except String (CompiledCircuit Specs.Poseidon.F) :=
  (TopLevelCircuit.ofPublic (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2)).compile
    { inputNames := ["in"] }
```

### Low-level `Operation` API (unchecked escape hatch)

When operating directly on raw `List (Operation F)` (bypassing `TopLevelCircuit`'s soundness and `Assumptions` checks), use `compileModule`, `compileR1CS`, and `compileR1CSBin`:

```lean
import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import Clean.Utils.Field
import Clean.Utils.Primes
import Clean.Utils.PairingPrimes
open Clean Backends.Circom

-- Two inputs `pub`, `priv`; witness `w = pub + priv` (output = var 2, var 1 private).
def ops : List (Operation (F p1009)) :=
  [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))]))]

def wasm : Except String ByteArray :=
  compileModule p1009 2 ["pub", "priv"] [2] ops 1 (numPrvInputs := 1)
def r1csJson : Except String String :=
  compileR1CS p1009 2 ["pub", "priv"] [2] ops 1 (numPrvInputs := 1)
def r1csBin : Except String ByteArray :=
  compileR1CSBin p1009 2 ["pub", "priv"] [2] ops 1 (numPrvInputs := 1)
```

To use the output, write the bytes to a file and hand them to snarkjs:

```bash
snarkjs r1cs info circuit.r1cs
snarkjs wtns calculate circuit.wasm input.json witness.wtns
snarkjs wtns check circuit.r1cs witness.wtns
```

End-to-end examples (including `wasm-validate`, `snarkjs wtns check`, BLS12-381, `SHA256.CompressBlock`, and `groth16` prove/verify with private inputs) live in [TestWasmCompile.lean](TestWasmCompile.lean) and [WasmDemo.lean](../../Examples/WasmDemo.lean).

## API

### `TopLevelCircuit` (`Clean.Backends.Circom.TopLevel`)

```lean
structure TopLevelOptions where
  inputNames : List String := [] -- optional FNV-1a input names (empty = lenient single-key array)
  optLevel : OptLevel := .O0     -- certified R1CS optimization & wire compaction (`.O0` / `.O1` / `.O2`)
```

Dot-notation compilation methods on `top : TopLevelCircuit (F p) PubInput PrvInput Output`:

- `top.compile (opts := {}) : Except String (CompiledCircuit (F p))` — produces `wasm`, `r1csBin`, and `constraints : CompiledConstraints (F p)` from a single shared flattening pass, with pretty-printed R1CS JSON serialized lazily on demand via `compiled.toR1CSJson`.
- `top.toWasm (opts := {}) : Except String ByteArray` — binary `.wasm` witness generator.
- `top.toR1CS (opts := {}) : Except String (CompiledConstraints (F p))` — extracted R1CS constraints and metadata.
- `top.toR1CSBin (opts := {}) : Except String ByteArray` — binary `.r1cs` file.
- `top.toR1CSJson (opts := {}) : Except String String` — pretty-printed R1CS JSON.

`TopLevelCircuit` uses the canonical `ProvablePair.instance` directly, so `size (ProvablePair PubInput PrvInput) = size PubInput + size PrvInput` and `Pub ++ Prv` wire ordering hold definitionally, with `numPrvInputs := size PrvInput` derived statically from the type.

Distinct witness-variable outputs are reused directly with zero overhead; if a circuit returns a constant, compound expression, pass-through input, or duplicate variable, `TopLevel.lean` automatically materializes a fresh equality-constrained output witness.

Convenience wrappers in `namespace Backends.Circom.TopLevelCircuit` (handy for tests or wrapping existing gadgets):

- `TopLevelCircuit.ofPublic` / `ofPrivate` / `ofSplit` — wrap `FormalCircuit`
- `TopLevelCircuit.ofGeneralPublic` / `ofGeneralPrivate` / `ofGeneralSplit` — wrap `GeneralFormalCircuit` (preserving `ProverAssumptions`, requiring `Assumptions` to depend only on `Pub` and not `Prv` or `ProverData`)
- `TopLevelCircuit.ofAssertionPublic` / `ofAssertionPrivate` / `ofAssertionSplit` — wrap `FormalAssertion` (`Output := unit`, with `ProverAssumptions` including `Spec`)

### Low-level entry points (`Compile.lean` / `R1CS.lean`, unchecked escape hatch)

These operate on raw `List (Operation F)` without enforcing `TopLevelCircuit` soundness/assumption boundaries. They still validate `fieldPrime = FiniteField.size F`, limb width, input/output indices, and witness IR support.

```lean
def compileModule (fieldPrime numInputs : ℕ) (inputNames : List String := [])
    (outputVarIdx : List ℕ := []) (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) : Except String ByteArray

def compileR1CS (fieldPrime numInputs : ℕ) (inputNames : List String := [])
    (outputVarIdx : List ℕ := []) (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) : Except String String

def compileR1CSBin (fieldPrime numInputs : ℕ) (inputNames : List String := [])
    (outputVarIdx : List ℕ := []) (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) : Except String ByteArray
```

| Parameter         | Meaning                                                                                                                                                     |
| ----------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `fieldPrime`      | The field prime, matching `FiniteField.size F` (e.g. `1009`, `BN254_PRIME`, `pBLS12_381`)                                                                   |
| `numInputs`       | Total number of input signals (`nPubInputs + nPrvInputs`)                                                                                                   |
| `inputNames`      | Optional input names (one per input, distinct). When given, validates `input.json` keys by FNV-1a hash; when empty, lenient mode accepts a single key array |
| `outputVarIdx`    | Optional witness variable indices of outputs (`≥ numInputs`, distinct), placed at signals `1..nOutputs`                                                     |
| `ops`             | The circuit's operations (`Operations F`), e.g. `circuit.operations numInputs`                                                                              |
| `numWords`        | Number of 64-bit limbs per field element (`defaultNumWords p`)                                                                                              |
| `numPrvInputs`    | Number of private inputs taken from the tail `[numInputs - numPrvInputs .. numInputs - 1]` (default `0`)                                                    |
| `privateInputIdx` | Explicit private-input variable indices (`< numInputs`, distinct); overrides `numPrvInputs` to allow private inputs at arbitrary positions                  |

### Choosing `numWords` (`defaultNumWords p`)

- `fieldPrime` must equal `FiniteField.size F`, be at least `2`, and be odd when `numWords > 1`.
- `numWords` must satisfy `numWords * 64 ≥ bitLength(fieldPrime)`.
- Use `1` only for primes ≤ 2³² so `(p - 1)² < 2⁶⁴` before modular reduction (enforced with an error otherwise).
- Use `2` for primes between 2³² and 2¹²⁸ (e.g. `pSHA256`), and `4` for both BN254 (254-bit) and BLS12-381 (255-bit).
- The external Circom 2 / `.r1cs` ABI word width (`abiN32 = 2 · ⌈bitLength(p) / 64⌉`, `n8 = 4 · abiN32`) is derived from `fieldPrime` independently of internal `numWords`, so 33–64-bit primes (like `pSHA256`) and custom `numWords` overrides always match `snarkjs` `.r1cs` / `.wtns` headers.

## Supported operations

| Operation                               | Status                                                                 |
| --------------------------------------- | ---------------------------------------------------------------------- |
| `const`, `add`, `mul`, `inv`            | ✅ Supported                                                            |
| `var`, `localVar`                       | ✅ Supported (linear-memory signal array & reusable step frame)         |
| `ofU64`                                 | ✅ Supported (zero-extends to `numWords` limbs, converts to Montgomery) |
| `val`                                   | ✅ Supported (keeps lowest 64 bits of integer representation)           |
| `ite` (if-else)                         | ✅ Supported (multi-value for multi-word)                               |
| `lt`, `neq`, `not`, `and` (booleans)    | ✅ Supported                                                            |
| `flt` (field-sorted `<`)                | ✅ Supported (limb-wise compare for multi-word)                         |
| `bit` (bit test)                        | ✅ Supported                                                            |
| `feq`                                   | ✅ Supported (pairwise limb compare for multi-word)                     |
| `lit`, `mapRange`, `envRange`, `bitsOf` | ✅ Supported (`mapRange` compiles to a WASM loop when contiguous)       |
| `append`                                | ✅ Supported                                                            |
| `listGet`                               | ✅ Supported (select-sum chain)                                         |
| `dataGet`, `hintGet`                    | ❌ Not representable in a standalone module (`.error`)                  |
| `native` witnesses (Lean closures)      | ❌ Not compilable (`.error`)                                            |
| `idx` (outside `mapRange`)              | ❌ Invalid (`.error`)                                                   |
| lookups / interactions                  | Ignored by witness generation; `.error` in R1CS export                 |

U64-sorted (`U64Expr`) arithmetic uses single 64-bit words with WASM's native wrap-around semantics. Division and remainder explicitly preserve Lean's total zero-divisor cases (`a / 0 = 0`, `a % 0 = a`) instead of trapping.

## Output format

### Signal layout (Circom 2 / snarkjs convention)

| Signal range                                          | Meaning                                             | Included in Groth16 `public.json`? |
| ----------------------------------------------------- | --------------------------------------------------- | ---------------------------------- |
| `0`                                                   | Constant `1`                                        | No (implicit)                      |
| `1 .. nOutputs`                                       | Declared outputs (`outputVarIdx`, in order)         | **Yes**                            |
| `1 + nOutputs .. nOutputs + nPubInputs`               | Public inputs                                       | **Yes**                            |
| `1 + nOutputs + nPubInputs .. nOutputs + numInputs`   | Private inputs                                      | No                                 |
| `1 + nOutputs + numInputs .. numInputs + numWitness`  | Remaining circuit witnesses                         | No                                 |
| `1 + numInputs + numWitness .. nVars - 1`             | Intermediate signals induced by quadratic asserts   | No                                 |

### Snarkjs ABI

The generated WASM module exports `getFieldNumLen32`, `getRawPrime`, `readSharedRWMemory`, `writeSharedRWMemory`, `getInputSignalSize`, `getInputSize` (= total public + private inputs), `getWitnessSize`, `setInputSignal`, `getWitness`, `getMessageChar`, `getVersion`, `getMinorVersion`, `getPatchVersion`, `init`, and `witness`.

`setInputSignal` reduces single-word inputs mod `p` (matching multi-word Montgomery canonicalization) and traps (`unreachable`) on out-of-range input indices or unknown strict-mode names; `getWitness` traps on indices `≥ getWitnessSize()`.

## Field arithmetic

- **Single-word (`p ≤ 2³²`)**: WASM `i64` arithmetic (`i64.mul` + `i64.rem_u`), with input reduction mod `p` at `setInputSignal`.
- **Multi-word (`numWords ≥ 2`, e.g. BN254 & BLS12-381)**: CIOS Montgomery multiplication (`$mul64x64`, `$fmul`, `$fadd`, `$finv`) with 64-bit limbs, valid for any odd prime `p < 2^(64·numWords)`. Values stay in Montgomery form (`x·R mod p`, `R = 2^(64·numWords)`) throughout witness and intermediate computation and are converted in-place at the entry/exit boundaries via `$toMontAt` / `$fromMontAt`.

## Certified R1CS Optimization & Wire Compaction

Three certified optimization levels are available via `TopLevelOptions.optLevel` (and internally via `compileConstraintsFromPlan`):

- **`.O0`** (default): shared symbolic product absorption (eliminates redundant intermediate wires for linear combinations around products), constant-row tautology/contradiction folding, and O(M) `Std.HashSet` row deduplication. Wire indices are unchanged (`wire2label` = identity).
- **`.O1`**: multi-round certified linear elimination of 1- and 2-variable linear constraints (`x = 0`, `x = k`, `a·x + b·y + c = 0`), preserving public signals `0 .. nOutputs + nPubInputs`, followed by certified wire compaction (`compactWires`).
- **`.O2`**: multi-round certified sparse Gaussian elimination over arbitrary-length linear constraints with single-pass O(M) length-bucket reordering, Markowitz `(quadOcc, totOcc)` pivot scoring (preferring internal witnesses over private inputs while still eliminating private-only rows such as `iden3/circom#252`), bounded fill-in, and certified wire compaction (`compactWires`).

At `.O1` and `.O2`, `compactWires` fixes the snarkjs witness prefix `0 .. nOutputs + nPubInputs + nPrvInputs` (`[1, outputs..., pubInputs..., prvInputs...]`) at identity and densely renumbers surviving witness wires `0 .. nVars - 1`. The `wireToLabel` map (`newWire ↦ origSignal`) is written both into `.r1cs` Section 3 (`wire2label`, with header `nLabels = nOrig`) and into a static `u32` WASM data segment so `$getWitnessSize` returns `nVars` and `$getWitness(i)` performs one `i32.load` indirection.

In addition, `FormalCircuit.simplify` (`Clean/Circuit/SimplifyFormal.lean`) provides a certified `Operations`-level multi-round simplifier that can eliminate linear constraints directly on a `FormalCircuit` before lowering.

### Certified soundness guarantees

These theorems reason over the in-memory Lean constraint list `CompiledConstraints.constraints` and the Lean witness pullback (`fun i => w (tbl.getD i i)`). Binary `.r1cs` / JSON serialization, WASM witness-generator execution, and `.wtns` file generation sit outside the mechanized theorem boundary and are covered by end-to-end `snarkjs` and `wasm-validate` tests.

- `TopLevelCircuit.soundness_r1cs`, `TopLevelCircuit.soundness_r1cs_opt`, and `TopLevelCircuit.soundness_compile_opt` (`R1CSSoundness.lean`): for any `OptLevel` (`.O0`/`.O1`/`.O2`), any witness `w` satisfying `CompiledConstraints.constraints` (from `top.toR1CS` or `top.compile`) satisfies `top.Spec` on the public inputs and outputs read from `w`, assuming only `top.PublicAssumptions`. At `.O0`, `top.Spec` holds for the exact private input in `w`; at `.O1`/`.O2`, private-input witness slots may be eliminated or unconstrained and carry no guarantee beyond `∃ prv, top.Spec pub prv out`.
- `compileConstraintsFromPlan_opt_forward_witness` (`R1CSSoundness.lean`): any witness `w` satisfying the `.O0` constraints satisfies the compacted `.O1`/`.O2` constraints when pulled back in Lean via `fun i => w (tbl.getD i i)`, preserving the full `0 .. nOutputs + nPubInputs + nPrvInputs` prefix.
- `compileConstraintsFromPlan_complete` (`R1CSSoundness.lean`): valid Clean environments induce satisfying `.O0` R1CS witnesses.

### Benchmark results (constraints / wires)

| Circuit (field)                             | Pre-absorption baseline | `--O0` (absorbing) | `--O1` (compacted) | `--O2` (compacted) | Circom `--O2` target |
| ------------------------------------------- | ----------------------- | ------------------ | ------------------ | ------------------ | -------------------- |
| Poseidon1 `t = 2` (BN254)                   | 617c / 619w             | 401c / 403w        | 338c / 340w        | **213c / 215w**    | 213c / 215w          |
| Poseidon2 `t = 3`, 1 pub + 1 prv (BN254)    | —                       | 496c / 499w        | 433c / 436w        | **240c / 243w**    | 240c / 243w          |
| `CompConstant` (BN254)                      | —                       | 265c / 519w        | —                  | **262c / 516w**    | —                    |
| `Num2Bits 64` (BN254)                       | —                       | 65c / 66w          | —                  | **65c / 66w**      | 65c / 66w            |
| `blsSplitCircuit` 1 pub + 1 prv (BLS12-381) | —                       | 3c / 6w            | —                  | **1c / 4w**        | 1c / 4w              |
| `SHA256.CompressBlock` (`pSHA256`)          | — / 80,705w             | 40,880c / 41,049w  | —                  | **39,656c / 39,825w** | —                 |

## Verification & testing

`lake build CleanTests` runs [TestWasmCompile.lean](TestWasmCompile.lean), [TestWasmSemantics.lean](TestWasmSemantics.lean), [TestR1CSSoundness.lean](TestR1CSSoundness.lean), [TestOptimize.lean](TestOptimize.lean), and [TestSimplify.lean](../../Utils/Test/TestSimplify.lean), which test:

- Representative IR constructs (`let`-steps, `flt`, `bit`, `bitsOf`, `envRange`, `append`, `listGet`, looped & unrolled `mapRange`, multi-word `val`, UInt64 division/remainder by 0) and negative validation checks (including `fieldPrime ≠ FiniteField.size F`);
- Direct multi-word modular arithmetic conformance for full-width 128-bit and 255-bit BLS12-381 primes, single-word `p = 2` inversion, WASM instance reuse, single-word mod-`p` input canonicalization, and `setInputSignal` / `getWitness` out-of-range trapping;
- BLS12-381 end-to-end verification: 255-bit `Num2Bits_strict` / `AliasCheck` / `Sign` / `Bits2Num_strict` / `Num2BitsNeg`, BLS12-381 Poseidon2, and a BLS12-381 Groth16 setup/prove/verify smoke test;
- Private inputs (`numPrvInputs` tail split and `privateInputIdx` arbitrary reordering, strict & lenient modes) verified with `snarkjs r1cs info`, `wtns calculate`, `wtns check`, and full BN254 `groth16` prove/verify confirming `public.json` excludes private inputs;
- Certified R1CS soundness, completeness, `--O1`/`--O2` optimization, wire compaction, and `FormalCircuit.simplify`: `#425` contradiction preservation, `#252` private-input elimination vs public-input preservation, compacted `--O2` Poseidon1 (`213c/215w`), Poseidon2 (`240c/243w`, including full BN254 `groth16` prove/verify), BLS12-381 (`1c/4w`), `CompConstant`, `Num2Bits 64`, and `SHA256.CompressBlock` (`39,656c/39,825w`);
- Direct `TopLevelCircuit` definitions (including split public/private circuits, Poseidon2 with private input, and in-circuit constrained private boolean XOR) plus `TopLevelCircuit.of*` wrappers (`ofPublic`, `ofPrivate`, `ofSplit`, `ofGeneral*`, `ofAssertion*`) and materialized non-witness outputs;
- Large-circuit scale tests: 16,000 4-limb BN254 witnesses (64K limbs, `wasm-validate` + `snarkjs wtns check`), 1,050 named inputs, and full `SHA256.CompressBlock` (all-public via `TopLevelCircuit.ofPublic`, verified against `Specs.SHA256.compressBlock`).

For writing circuit witnesses, see [doc/witgen-authoring.md](../../../doc/witgen-authoring.md).

## Performance

- **Linear lowering**: the export path (flattening → WASM instructions → binary, and R1CS extraction) is linear in program size. Instruction accumulation uses O(1) consing (`CodeBuilder`), and signal layout lookup uses an O(1) table. Regression tests cover 2,000-witness lists, a 3,000-element `mapRange`, and 128-bit `Num2Bits`.
- **Run the compiler natively for large circuits**: `#eval!` blocks and `lake env lean --run` execute through Lean's bytecode interpreter, which is much slower than native code. For big circuits, use `set_option eval.useNative true` or invoke the compiler from a native `lean_exe`.
- **Expression shape matters**: avoid `e + e` over a shared subtree (e.g. an `e2 := e2 + e2` loop accumulator), because `flattenExpr` and `compileExpr` are structural recursions with no sharing and would traverse 2^N nodes. Write `e2 * 2` instead so the power-of-two stays linear.

## Known limitations

- **32-bit WASM linear memory**: total signal + step memory must fit within 4 GiB (the WebAssembly MVP 32-bit address space); exceeding it fails at compile time.
- **`dataGet` / `hintGet`**: committed/uncommitted prover data from the Lean environment is not representable in a standalone WASM module and fails with `.error`.
- **R1CS export**: lookups and interactions cannot be expressed as quadratic constraints and are rejected. Note that `snarkjs r1cs export json` and `snarkjs wtns check` only support known pairing curve primes (BN254, BLS12-381); `r1cs info`, `wtns calculate`, and `wtns export json` work for any prime.
- **`init(sanityCheck)`**: the Circom 2 `sanityCheck` flag is accepted but ignored; use `snarkjs wtns check` to verify witness satisfaction against `.r1cs`.

## References

- [snarkjs](https://github.com/iden3/snarkjs)
- [Circom 2 witness-calculator ABI](https://github.com/iden3/circom_runtime/blob/master/js/witness_calculator.js)
- [WASM binary format](https://webassembly.github.io/spec/core/binary/)
- [Montgomery multiplication](https://en.wikipedia.org/wiki/Montgomery_modular_multiplication)
