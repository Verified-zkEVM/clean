/-
Type-safe compilation entry points for `FormalCircuit`, `GeneralFormalCircuit`,
and `FormalAssertion` over prime fields `F p`.

Automatically derives:
- `fieldPrime` (`p`) from `F p`,
- `numWords` via `defaultNumWords p` (`1` for `p ≤ 2^32`, `max 2 ⌈bitLength(p)/64⌉`
  otherwise — `4` for both 254-bit BN254 and 255-bit BLS12-381),
- `numInputs` from `ProvableType.size Input`,
- `outputVarIdx` from `ElaboratedCircuit.output` (materializing constrained
  output witnesses automatically if an output element is a constant, compound
  expression, pass-through input, or duplicate variable).

Supports public/private input partitioning both via `CompileConfig`
(`numPrvInputs` / `privateInputIdx`) and at the type level via
`FormalCircuit (F p) (ProvablePair Pub Prv) Output` (`compileSplitCircuit*`).
-/
module

public import Clean.Circuit.Formal
public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
import Std.Data.HashMap

open Clean

public section

namespace Backends.Circom

/-- Configuration for compiling a typed Clean circuit (`FormalCircuit`,
    `GeneralFormalCircuit`, `FormalAssertion`) to Circom 2 / snarkjs artifacts. -/
structure CompileConfig where
  /-- Number of private inputs taken from the tail of the flattened input
      vector (used when `privateInputIdx` is empty). Default `0` (all public). -/
  numPrvInputs : ℕ := 0
  /-- Explicit circuit-variable indices of private inputs (subset of
      `0 .. size Input - 1`). When non-empty, overrides `numPrvInputs` so
      private inputs can occupy arbitrary positions in `Input`. -/
  privateInputIdx : List ℕ := []
  /-- Optional input signal names (one per flattened input element).
      Empty enables lenient mode (single JSON key holding all inputs);
      non-empty enables strict Circom 2 FNV-1a key matching. -/
  inputNames : List String := []
  /-- Optional override for 64-bit limbs per field element.
      `none` (default) uses `defaultNumWords p` (`1` for `p ≤ 2^32`,
      `max 2 ⌈bitLength(p) / 64⌉` otherwise, e.g. `4` for BN254 and BLS12-381). -/
  numWords : Option ℕ := none
deriving Repr, Inhabited

/-- Bundled snarkjs-ready artifacts produced from a typed Clean circuit. -/
structure CompiledCircuit where
  wasm : ByteArray
  r1csBin : ByteArray
  r1csJson : String

/-- Inspect a circuit's output expressions and return `(ops', outputVarIdx)`:
    - Distinct witness variables (`v ∈ [numInputs, numInputs + witnessTotal)`)
      are reused directly with zero extra witnesses or constraints.
    - Constants, compound expressions, pass-through inputs (`v < numInputs`),
      or duplicate output variables are materialized into fresh equality-constrained
      output witnesses (`w ← witness e; w === e`) appended to `ops`. -/
private def resolveOutputVars {p : ℕ} [Fact p.Prime]
    (ops : List (Operation (F p))) (numInputs : ℕ)
    (outExprs : List (Expression (F p))) :
    List (Operation (F p)) × List ℕ :=
  let witnessTotal := (Operations.toFlat ops).foldl
    (fun (w : ℕ) (op : FlatOperation (F p)) =>
      match op with
      | .witness m _ => w + m
      | _ => w) 0
  let totalVars := numInputs + witnessTotal
  let rec go (nextVar : ℕ) (used : Std.HashMap ℕ Unit)
      (extraRev : List (Operation (F p))) (outRev : List ℕ) :
      List (Expression (F p)) → List (Operation (F p)) × List ℕ
    | [] =>
      let finalOps := if extraRev.isEmpty then ops else ops ++ extraRev.reverse
      (finalOps, outRev.reverse)
    | e :: rest =>
      match e with
      | .var ⟨v⟩ =>
        if v ≥ numInputs ∧ v < totalVars ∧ !used.contains v then
          go nextVar (used.insert v ()) extraRev (v :: outRev) rest
        else
          let wOp : Operation (F p) := .witness 1 (.ir [] (.lit #v[.expr e]))
          let aOp : Operation (F p) := .assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e))
          go (nextVar + 1) used (aOp :: wOp :: extraRev) (nextVar :: outRev) rest
      | _ =>
        let wOp : Operation (F p) := .witness 1 (.ir [] (.lit #v[.expr e]))
        let aOp : Operation (F p) := .assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e))
        go (nextVar + 1) used (aOp :: wOp :: extraRev) (nextVar :: outRev) rest
  go totalVars {} [] [] outExprs

private structure PreparedFormalCircuit (p : ℕ) [Fact p.Prime] where
  numInputs : ℕ
  numWords : ℕ
  ops : List (Operation (F p))
  outputVarIdx : List ℕ

private def prepareFormalBase {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuitBase (F p) Input Output)
    (cfg : CompileConfig) : PreparedFormalCircuit p :=
  let numInputs := size Input
  let inputVar : Var Input (F p) := varFromOffset Input 0
  let rawOps := (circuit.main inputVar).operations numInputs
  let outVar : Output (Expression (F p)) := circuit.output inputVar numInputs
  let outExprs := (toElements outVar).toList
  let (ops, outputVarIdx) := resolveOutputVars rawOps numInputs outExprs
  let numWords := cfg.numWords.getD (defaultNumWords p)
  { numInputs, numWords, ops, outputVarIdx }

/-! ## `FormalCircuitBase` entry points -/

/-- Compile a `FormalCircuitBase (F p) Input Output` to a Circom 2 WASM module. -/
def compileFormalBaseWasm {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuitBase (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  let prep := prepareFormalBase circuit cfg
  compileModule p prep.numInputs cfg.inputNames prep.outputVarIdx prep.ops prep.numWords
    cfg.numPrvInputs cfg.privateInputIdx

/-- Compile a `FormalCircuitBase (F p) Input Output` to pretty-printed R1CS JSON. -/
def compileFormalBaseR1CS {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuitBase (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String String :=
  let prep := prepareFormalBase circuit cfg
  compileR1CS p prep.numInputs cfg.inputNames prep.outputVarIdx prep.ops prep.numWords
    cfg.numPrvInputs cfg.privateInputIdx

/-- Compile a `FormalCircuitBase (F p) Input Output` to binary `.r1cs`. -/
def compileFormalBaseR1CSBin {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuitBase (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  let prep := prepareFormalBase circuit cfg
  compileR1CSBin p prep.numInputs cfg.inputNames prep.outputVarIdx prep.ops prep.numWords
    cfg.numPrvInputs cfg.privateInputIdx

/-- Compile a `FormalCircuitBase (F p) Input Output` to WASM, binary `.r1cs`,
    and JSON R1CS in one call. -/
def compileFormalBase {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuitBase (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String CompiledCircuit := do
  let prep := prepareFormalBase circuit cfg
  let wasm ← compileModule p prep.numInputs cfg.inputNames prep.outputVarIdx prep.ops prep.numWords
    cfg.numPrvInputs cfg.privateInputIdx
  let r1csBin ← compileR1CSBin p prep.numInputs cfg.inputNames prep.outputVarIdx prep.ops prep.numWords
    cfg.numPrvInputs cfg.privateInputIdx
  let r1csJson ← compileR1CS p prep.numInputs cfg.inputNames prep.outputVarIdx prep.ops prep.numWords
    cfg.numPrvInputs cfg.privateInputIdx
  pure { wasm, r1csBin, r1csJson }

/-! ## `FormalCircuit` entry points -/

/-- Compile a `FormalCircuit (F p) Input Output` to a Circom 2 WASM module. -/
def compileFormalCircuitWasm {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  compileFormalBaseWasm circuit.base cfg

/-- Compile a `FormalCircuit (F p) Input Output` to pretty-printed R1CS JSON. -/
def compileFormalCircuitR1CS {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String String :=
  compileFormalBaseR1CS circuit.base cfg

/-- Compile a `FormalCircuit (F p) Input Output` to binary `.r1cs`. -/
def compileFormalCircuitR1CSBin {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  compileFormalBaseR1CSBin circuit.base cfg

/-- Compile a `FormalCircuit (F p) Input Output` to WASM, binary `.r1cs`, and JSON R1CS. -/
def compileFormalCircuit {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : FormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String CompiledCircuit :=
  compileFormalBase circuit.base cfg

/-! ## Public/private split `FormalCircuit` entry points -/

/-- Compile a `FormalCircuit (F p) (ProvablePair Pub Prv) Output` where `Pub`
    holds the public inputs and `Prv` holds the private inputs, automatically
    deriving `nPubInputs = size Pub` and `nPrvInputs = size Prv` from the types.
    Accepts any `ProvableType` instance on `ProvablePair Pub Prv` (including
    specialized high-priority instances like `fieldPair`). -/
def compileSplitCircuitWasm {p : ℕ} [Fact p.Prime]
    {Pub Prv Output : TypeMap} [ProvableType Pub] [ProvableType Prv]
    [ProvableType (ProvablePair Pub Prv)] [ProvableType Output]
    (circuit : FormalCircuit (F p) (ProvablePair Pub Prv) Output)
    (inputNames : List String := []) (numWords : Option ℕ := none) :
    Except String ByteArray :=
  compileFormalBaseWasm circuit.base
    { numPrvInputs := size Prv, inputNames, numWords }

/-- Compile a public/private-split `FormalCircuit` to pretty-printed R1CS JSON. -/
def compileSplitCircuitR1CS {p : ℕ} [Fact p.Prime]
    {Pub Prv Output : TypeMap} [ProvableType Pub] [ProvableType Prv]
    [ProvableType (ProvablePair Pub Prv)] [ProvableType Output]
    (circuit : FormalCircuit (F p) (ProvablePair Pub Prv) Output)
    (inputNames : List String := []) (numWords : Option ℕ := none) :
    Except String String :=
  compileFormalBaseR1CS circuit.base
    { numPrvInputs := size Prv, inputNames, numWords }

/-- Compile a public/private-split `FormalCircuit` to binary `.r1cs`. -/
def compileSplitCircuitR1CSBin {p : ℕ} [Fact p.Prime]
    {Pub Prv Output : TypeMap} [ProvableType Pub] [ProvableType Prv]
    [ProvableType (ProvablePair Pub Prv)] [ProvableType Output]
    (circuit : FormalCircuit (F p) (ProvablePair Pub Prv) Output)
    (inputNames : List String := []) (numWords : Option ℕ := none) :
    Except String ByteArray :=
  compileFormalBaseR1CSBin circuit.base
    { numPrvInputs := size Prv, inputNames, numWords }

/-- Compile a public/private-split `FormalCircuit` to WASM, binary `.r1cs`, and JSON R1CS. -/
def compileSplitCircuit {p : ℕ} [Fact p.Prime]
    {Pub Prv Output : TypeMap} [ProvableType Pub] [ProvableType Prv]
    [ProvableType (ProvablePair Pub Prv)] [ProvableType Output]
    (circuit : FormalCircuit (F p) (ProvablePair Pub Prv) Output)
    (inputNames : List String := []) (numWords : Option ℕ := none) :
    Except String CompiledCircuit :=
  compileFormalBase circuit.base
    { numPrvInputs := size Prv, inputNames, numWords }

/-! ## `GeneralFormalCircuit` entry points -/

/-- Compile a `GeneralFormalCircuit (F p) Input Output` to a Circom 2 WASM module. -/
def compileGeneralCircuitWasm {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  compileFormalBaseWasm circuit.base cfg

/-- Compile a `GeneralFormalCircuit (F p) Input Output` to pretty-printed R1CS JSON. -/
def compileGeneralCircuitR1CS {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String String :=
  compileFormalBaseR1CS circuit.base cfg

/-- Compile a `GeneralFormalCircuit (F p) Input Output` to binary `.r1cs`. -/
def compileGeneralCircuitR1CSBin {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  compileFormalBaseR1CSBin circuit.base cfg

/-- Compile a `GeneralFormalCircuit (F p) Input Output` to WASM, binary `.r1cs`, and JSON R1CS. -/
def compileGeneralCircuit {p : ℕ} [Fact p.Prime]
    {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (circuit : GeneralFormalCircuit (F p) Input Output)
    (cfg : CompileConfig := {}) : Except String CompiledCircuit :=
  compileFormalBase circuit.base cfg

/-! ## `FormalAssertion` entry points -/

/-- Compile a `FormalAssertion (F p) Input` (0 outputs) to a Circom 2 WASM module. -/
def compileFormalAssertionWasm {p : ℕ} [Fact p.Prime]
    {Input : TypeMap} [ProvableType Input]
    (circuit : FormalAssertion (F p) Input)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  compileFormalBaseWasm circuit.base cfg

/-- Compile a `FormalAssertion (F p) Input` (0 outputs) to pretty-printed R1CS JSON. -/
def compileFormalAssertionR1CS {p : ℕ} [Fact p.Prime]
    {Input : TypeMap} [ProvableType Input]
    (circuit : FormalAssertion (F p) Input)
    (cfg : CompileConfig := {}) : Except String String :=
  compileFormalBaseR1CS circuit.base cfg

/-- Compile a `FormalAssertion (F p) Input` (0 outputs) to binary `.r1cs`. -/
def compileFormalAssertionR1CSBin {p : ℕ} [Fact p.Prime]
    {Input : TypeMap} [ProvableType Input]
    (circuit : FormalAssertion (F p) Input)
    (cfg : CompileConfig := {}) : Except String ByteArray :=
  compileFormalBaseR1CSBin circuit.base cfg

/-- Compile a `FormalAssertion (F p) Input` (0 outputs) to WASM, binary `.r1cs`, and JSON R1CS. -/
def compileFormalAssertion {p : ℕ} [Fact p.Prime]
    {Input : TypeMap} [ProvableType Input]
    (circuit : FormalAssertion (F p) Input)
    (cfg : CompileConfig := {}) : Except String CompiledCircuit :=
  compileFormalBase circuit.base cfg

end Backends.Circom
