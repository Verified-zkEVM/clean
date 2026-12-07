# Clean Circom / WASM Backend

A compiler written in Lean that turns [Clean](https://github.com/Verified-zkEVM/clean) circuits into standalone artifacts the [snarkjs](https://github.com/iden3/snarkjs) toolchain can consume directly:

- **Binary WASM witness-generation modules** implementing the [Circom 2 witness-calculator ABI](https://github.com/iden3/circom_runtime/blob/master/js/witness_calculator.js) — `snarkjs wtns calculate circuit.wasm input.json witness.wtns` works out of the box.
- **R1CS constraint files** in two formats: a pretty-printed JSON object, and the binary `.r1cs` format consumed directly by `snarkjs r1cs info`, `wtns check`, `groth16 setup`, and the other `r1cs` subcommands.

Because the compiler itself is written in Lean, every output is built from the same formal definitions the rest of Clean's verification machinery uses, and the end-to-end test harness checks generated witnesses and proofs against Lean ground truth.

## What it has to offer

- **Circom 2 ABI compatibility**: the emitted module exports the full witness-calculator interface (`init`, `witness`, `getWitness`, `setInputSignal`, ...), so it drops into the standard snarkjs flow without wrappers.
- **Public & private inputs (`nPubInputs` / `nPrvInputs`)**: supports partitioning circuit inputs into public and private inputs in both WASM witness generation and JSON/binary `.r1cs`, following the standard Circom 2 signal layout (`0` = constant 1, outputs, public inputs, private inputs, remaining witnesses, intermediates).
- **Type-safe `FormalCircuit` entry points**: `Formal.lean` compiles `FormalCircuit`, `GeneralFormalCircuit`, `FormalAssertion`, and public/private-split `ProvablePair` circuits directly — automatically deriving `fieldPrime`, `numWords`, `numInputs`, and `outputVarIdx` from Lean types and `ElaboratedCircuit`.
- **Scalable, memory-backed WASM lowering**: modeled after Circom's WASM witness generator, all signals and per-op let-steps live in WASM linear memory and large circuits are chunked across helper functions with a constant `2·numWords + 3` WASM locals and 0 parameters per function (tested on 16K 4-limb BN254 witnesses and full 80,705-signal `SHA256.CompressBlock`).
- **Multiprecision field arithmetic**: CIOS Montgomery multiplication for primes up to arbitrary width (including 254-bit BN254 and 255-bit BLS12-381 at `numWords = 4`, `n8 = 32`, `n32 = 8`), checked end-to-end against Lean ground truth and integer modular arithmetic; single-word fast path for primes ≤ 2³².
- **Never silently wrong**: the compiler is total: every unsupported instruction, unknown label, invalid input/output index, or `native` witness fails at *compile time* with a descriptive `Except String` error instead of emitting a broken module.
- **No runtime dependencies**: the output is a self-contained binary `.wasm` file plus `.r1cs`/`.json` constraint files; no Lean runtime or WASI needed.

## Architecture

Both backends share a single layout-planning and flattening pass over the circuit's operations:

```
FormalCircuit / GeneralFormalCircuit / FormalAssertion (Formal.lean)
        │  derives p, numWords, numInputs, outputVarIdx
        ▼
Clean circuit operations (List (Operation F))
        │  prepareCircuitPlan (Operations.toFlat + O(1) varToSignal table)
        ▼
List (FlatOperation F)
        ├──► Compile.lean ──► Ast.lean (typed WASM AST) ──► Binary.lean ──► .wasm
        └──► R1CS.lean    ──► R1CS JSON + binary .r1cs (constraints + prime metadata)
```

| File           | Role                                                                                   |
| -------------- | -------------------------------------------------------------------------------------- |
| `Formal.lean`  | Type-safe entry points over `FormalCircuit`, `GeneralFormalCircuit`, `FormalAssertion` |
| `Compile.lean` | Shared layout planner, memory-backed chunked WASM code generation, Circom 2 ABI        |
| `Ast.lean`     | Typed WASM AST (instructions, functions, modules)                                      |
| `Binary.lean`  | LEB128/binary encoding of the AST into a `.wasm` byte array, with validation errors    |
| `R1CS.lean`    | Quadratic-constraint extraction, JSON serialization, binary `.r1cs` encoding           |

### Linear Memory & Chunked WASM Lowering

Following Circom's WASM strategy, the emitted module stores all circuit state in linear memory rather than WASM locals:

```
Byte offset                                      Contents
─────────────────────────────────────────────────────────────────────────────────────
0 .. 3                                           computedFlag (i32: 0 or 1)
4 .. 4 + abiN32 * 4 - 1                          Shared RW memory (SRWM, abiN32 × i32)
signalBase .. stepBase - 1                       Signal array (8-byte aligned, totalSignals × signalBytes)
stepBase .. inputTableBase - 1                   Reusable let-step frame (maxSteps × signalBytes)
inputTableBase .. memNeeded - 1                  Optional lenient-mode input address table
```

- **Constant locals per function**: every compute chunk uses 0 parameters and `2·numWords + 3` locals (`2·numWords` expression scratch, 1 `listGet` index, 1 `mapRange` loop index, 1 `mapRange` output pointer — 11 locals for BN254/BLS12-381). Every intermediate chunk uses 0 parameters and `numWords` locals. `$getWitness` and `$witness` use 0 extra locals and delegate to a shared `$runWitness` helper.
- **Function chunking**: witness ops and intermediate assertions are split across `$compute_0`, `$compute_1`, … and `$intermediates_0`, `$intermediates_1`, … whenever a chunk exceeds 8,192 instructions, keeping every function body small for fast V8 JIT compilation.
- **In-place Montgomery conversion**: for multi-word primes (`numWords > 1`), `$runWitness` runs a single compact WASM loop (`$toMontAt`) to convert inputs to Montgomery form at entry, keeps all signals in Montgomery form during witness and intermediate computation (eliminating per-read conversions), and runs one loop (`$fromMontAt`) to convert all signals back to normal form at exit.
- **Compact IR lowering**: contiguous `mapRange` compiles to a real WASM `loop` (O(1) code size); `bitsOf` writes `0` or `mont(1)` directly without per-bit `$fmul` calls; strict input dispatch (`getInputSignalSize` / `setInputSignal`) uses flat `if`/branch sequences with constant control depth (≤ 2).

## Quick start

### Type-safe `FormalCircuit` API (recommended)

```lean
import Clean.Backends.Circom.Formal
import Clean.Circomlib.Poseidon
open Backends.Circom

-- Automatically derives BN254_PRIME, numWords = 4, numInputs = 1, outputVarIdx = [401].
def poseidon1 : Except String CompiledCircuit :=
  compileFormalCircuit (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2)
    { inputNames := ["in"] }

-- Poseidon2 with 1 public input and 1 private input (`public.json` excludes `priv`).
def poseidon2 : Except String CompiledCircuit :=
  compileFormalCircuit Circomlib.Poseidon.Poseidon2.circuit
    { numPrvInputs := 1, inputNames := ["pub", "priv"] }
```

For circuits whose input type is `ProvablePair Pub Prv`, `compileSplitCircuit` derives `nPubInputs = size Pub` and `nPrvInputs = size Prv` directly from the types:

```lean
def compiled : Except String CompiledCircuit :=
  compileSplitCircuit mySplitCircuit ["pub", "priv"]
```

### Low-level `Operation` API

```lean
import Clean.Backends.Circom.Compile
import Clean.Backends.Circom.R1CS
import Clean.Utils.Field
import Clean.Utils.Primes
import Clean.Utils.PairingPrimes
open Backends.Circom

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

### Type-safe entry points (`Clean.Backends.Circom.Formal`)

```lean
structure CompileConfig where
  numPrvInputs : ℕ := 0          -- tail private input count (when privateInputIdx is empty)
  privateInputIdx : List ℕ := [] -- explicit private input variable indices (arbitrary positions)
  inputNames : List String := [] -- optional FNV-1a input names (empty = lenient single-key array)
  numWords : Option ℕ := none    -- override limb count (default = `defaultNumWords p`)
```

- `compileFormalCircuit` / `compileFormalCircuitWasm` / `compileFormalCircuitR1CS` / `compileFormalCircuitR1CSBin` — for `FormalCircuit (F p) Input Output`
- `compileSplitCircuit` / `compileSplitCircuitWasm` / `compileSplitCircuitR1CS` / `compileSplitCircuitR1CSBin` — for `FormalCircuit (F p) (ProvablePair Pub Prv) Output`
- `compileGeneralCircuit` / `compileGeneralCircuitWasm` / `compileGeneralCircuitR1CS` / `compileGeneralCircuitR1CSBin` — for `GeneralFormalCircuit (F p) Input Output`
- `compileFormalAssertion` / `compileFormalAssertionWasm` / `compileFormalAssertionR1CS` / `compileFormalAssertionR1CSBin` — for `FormalAssertion (F p) Input` (`nOutputs = 0`)

The bundled `CompiledCircuit` returned by `compile*Circuit` / `compileFormalAssertion` contains `wasm` and `r1csBin`, computed from a single shared flattening pass, with pretty-printed R1CS JSON serialized lazily on demand via `compiled.toR1CSJson`.

Distinct witness-variable outputs are reused directly with zero overhead; if a circuit returns a constant, compound expression, pass-through input, or duplicate variable, `Formal.lean` automatically materializes a fresh equality-constrained output witness.

### Low-level entry points (`Compile.lean` / `R1CS.lean`)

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
| `fieldPrime`      | The field prime (e.g. `1009`, `BN254_PRIME`, `pBLS12_381`)                                                                                                  |
| `numInputs`       | Total number of input signals (`nPubInputs + nPrvInputs`)                                                                                                   |
| `inputNames`      | Optional input names (one per input, distinct). When given, validates `input.json` keys by FNV-1a hash; when empty, lenient mode accepts a single key array |
| `outputVarIdx`    | Optional witness variable indices of outputs (`≥ numInputs`, distinct), placed at signals `1..nOutputs`                                                     |
| `ops`             | The circuit's operations (`Operations F`), e.g. `circuit.operations numInputs`                                                                              |
| `numWords`        | Number of 64-bit limbs per field element (`defaultNumWords p`)                                                                                              |
| `numPrvInputs`    | Number of private inputs taken from the tail `[numInputs - numPrvInputs .. numInputs - 1]` (default `0`)                                                    |
| `privateInputIdx` | Explicit private-input variable indices (`< numInputs`, distinct); overrides `numPrvInputs` to allow private inputs at arbitrary positions                  |

### Choosing `numWords` (`defaultNumWords p`)

- `fieldPrime` must be at least `2` (and odd when `numWords > 1`).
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

## Field arithmetic

- **Single-word (`p ≤ 2³²`)**: WASM `i64` arithmetic (`i64.mul` + `i64.rem_u`).
- **Multi-word (`numWords ≥ 2`, e.g. BN254 & BLS12-381)**: CIOS Montgomery multiplication (`$mul64x64`, `$fmul`, `$fadd`, `$finv`) with 64-bit limbs, valid for any odd prime `p < 2^(64·numWords)`. Values stay in Montgomery form (`x·R mod p`, `R = 2^(64·numWords)`) throughout witness and intermediate computation and are converted in-place at the entry/exit boundaries via `$toMontAt` / `$fromMontAt`.

## Verification & testing

`lake build CleanTests` runs [TestWasmCompile.lean](TestWasmCompile.lean) and [TestWasmSemantics.lean](TestWasmSemantics.lean), which test:

- Representative IR constructs (`let`-steps, `flt`, `bit`, `bitsOf`, `envRange`, `append`, `listGet`, looped & unrolled `mapRange`, multi-word `val`, UInt64 division/remainder by 0) and negative validation checks;
- Direct multi-word modular arithmetic conformance for full-width 128-bit and 255-bit BLS12-381 primes;
- BLS12-381 end-to-end verification: 255-bit `Num2Bits_strict` / `AliasCheck` / `Sign` / `Bits2Num_strict` / `Num2BitsNeg`, BLS12-381 Poseidon2, and a BLS12-381 Groth16 setup/prove/verify smoke test;
- Private inputs (`numPrvInputs` tail split and `privateInputIdx` arbitrary reordering, strict & lenient modes) verified with `snarkjs r1cs info`, `wtns calculate`, `wtns check`, and full BN254 `groth16` prove/verify confirming `public.json` excludes private inputs;
- Type-safe compilation of `FormalCircuit` (Poseidon1, Poseidon2 with private input, BLS12-381, non-witness outputs), `GeneralFormalCircuit` (`Num2Bits`), `FormalAssertion`, and `ProvablePair` split circuits;
- Scale tests: 16,000 4-limb BN254 witnesses (64K limbs, `wasm-validate` + `snarkjs wtns check`), 1,050 named inputs, and full `SHA256.CompressBlock` (80,705 signals, verified against `Specs.SHA256.compressBlock`).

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
