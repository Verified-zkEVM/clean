/-
R1CS Constraint Export

Converts Clean circuit operations to R1CS constraints in both formats
consumed by the snarkjs toolchain:

* JSON (`compileR1CS`) — the pretty-printed constraint object;
* binary `.r1cs` (`compileR1CSBin`) — the r1csfile format read by
  `snarkjs r1cs info`, `groth16 setup`, and the other `r1cs` subcommands.

Uses the shared layout and flattening logic from Compile.lean.
-/
module

public import Clean.Circuit.Expression
public import Clean.Circuit.Operations
public import Clean.Backends.Circom.Compile

open Clean

public section

open Lean

namespace Backends.Circom

open Expression (const add mul)

variable {F : Type} [FiniteField F]

private def bitsPerByte : ℕ := 8

def processOps (vm : VarMap) (ops : List (FlatOperation F)) (st : FlattenState F) :
    Except String (List (Constraint F) × ℕ) :=
  match ops with
  | [] => pure (st.constraints, st.nextSignal)
  | .witness _ _ :: rest => processOps vm rest st
  | .assert e@(.add (.mul a b) (.mul (.const c) z)) :: rest => do
    if c = -1 ∨ c = 1 then
      let (la, st1) ← flattenExpr vm a st
      let (lb, st2) ← flattenExpr vm b st1
      -- Linearize a·b exactly like the WASM witness module does (it flattens
      -- the whole assert in order: the product first, then z), so intermediate
      -- numbering stays in sync: k = a·b, then k ± z = 0. A constant factor
      -- collapses into a scalar, no intermediate.
      if isConstant la ∨ isConstant lb then
        let (lz, st3) ← flattenExpr vm z st2
        let lz' := if c = -1 then lz else scaleLinComb (-1 : F) lz
        processOps vm rest { st3 with constraints := (la, lb, lz') :: st3.constraints }
      else
        let k := st2.nextSignal
        let st3 : FlattenState F := { nextSignal := k + 1, constraints := (la, lb, [(k, (1 : F))]) :: st2.constraints }
        let (lz, st4) ← flattenExpr vm z st3
        let lz' := if c = -1 then scaleLinComb (-1 : F) lz else lz
        let lc := addLinCombs [(k, (1 : F))] lz'
        processOps vm rest { st4 with constraints := (lc, [(0, (1 : F))], []) :: st4.constraints }
    else
      let (lc, st1) ← flattenExpr vm e st
      processOps vm rest { st1 with constraints := (lc, [(0, (1 : F))], []) :: st1.constraints }
  | .assert e@(.add (.mul (.const c) z) (.mul a b)) :: rest => do
    if c = -1 ∨ c = 1 then
      -- Match the original expression order used by WASM: z before a*b.
      let (lz, stZ) ← flattenExpr vm z st
      let (la, st1) ← flattenExpr vm a stZ
      let (lb, st2) ← flattenExpr vm b st1
      if isConstant la ∨ isConstant lb then
        let lz' := if c = -1 then lz else scaleLinComb (-1 : F) lz
        processOps vm rest { st2 with constraints := (la, lb, lz') :: st2.constraints }
      else
        let k := st2.nextSignal
        let st3 : FlattenState F := { nextSignal := k + 1, constraints := (la, lb, [(k, (1 : F))]) :: st2.constraints }
        let lz' := if c = -1 then scaleLinComb (-1 : F) lz else lz
        let lc := addLinCombs [(k, (1 : F))] lz'
        processOps vm rest { st3 with constraints := (lc, [(0, (1 : F))], []) :: st3.constraints }
    else
      let (lc, st1) ← flattenExpr vm e st
      processOps vm rest { st1 with constraints := (lc, [(0, (1 : F))], []) :: st1.constraints }
  | .assert e :: rest => do
      let (lc, st1) ← flattenExpr vm e st
      processOps vm rest { st1 with constraints := (lc, [(0, (1 : F))], []) :: st1.constraints }
  | .lookup _ :: _ => .error "processOps: lookup constraints cannot be represented in R1CS"
  | .interact _ :: _ => .error "processOps: interactions cannot be represented in R1CS"

/-- Convert a linear combination to a sparse JSON object: {"signalIndex": "coeff", ...} -/
def linCombToJson (lc : List (ℕ × F)) : Json :=
  Json.mkObj (lc.map fun (i, coeff) =>
    (toString i, Json.str (toString (FiniteField.val coeff))))

/-- Convert a constraint (A, B, C) to a JSON array of three sparse objects. -/
def constraintToJson (c : Constraint F) : Json :=
  let (a, b, c') := c
  Json.arr #[linCombToJson a, linCombToJson b, linCombToJson c']

/-- Extracted R1CS constraints and header metadata ready for binary `.r1cs`
    or JSON serialization. -/
structure CompiledConstraints (F : Type) where
  fieldPrime : ℕ
  constraints : List (Constraint F)
  nVars : ℕ
  nOutputs : ℕ
  n8 : ℕ
  nPubInputs : ℕ
  nPrvInputs : ℕ

/-- Extract R1CS constraints from a validated `CircuitPlan` (shared with `TopLevel.lean`
    so operation flattening and layout validation only run once). -/
def compileConstraintsFromPlan (plan : CircuitPlan F) :
    Except String (CompiledConstraints F) := do
  let totalSignals := 1 + plan.vm.numInputs + plan.witnessCount  -- +1 for constant signal
  let st : FlattenState F := { nextSignal := totalSignals }
  let (allConstraints, nVars) ← processOps plan.vm plan.flatOps st
  let fieldPrime := plan.vm.prime
  let primeBits := Nat.log2 fieldPrime + 1
  let n8 : ℕ := (primeBits + bitsPerByte - 1) / bitsPerByte
  pure {
    fieldPrime
    constraints := allConstraints.reverse
    nVars
    nOutputs := plan.vm.numOutputs
    n8
    nPubInputs := plan.numPubInputs
    nPrvInputs := plan.numPrvInputs
  }

/-- Serialize extracted constraints to pretty-printed snarkjs-compatible R1CS JSON. -/
def CompiledConstraints.toJson (cc : CompiledConstraints F) : String :=
  let constraintsArr := Json.arr (cc.constraints.map constraintToJson |>.toArray)
  let json := Json.mkObj [
    ("n8", Json.num cc.n8),
    ("prime", Json.str (toString cc.fieldPrime)),
    ("nVars", Json.num cc.nVars),
    ("nOutputs", Json.num cc.nOutputs),
    ("nPubInputs", Json.num cc.nPubInputs),
    ("nPrvInputs", Json.num cc.nPrvInputs),
    ("nLabels", Json.num cc.nVars),
    ("nConstraints", Json.num cc.constraints.length),
    ("constraints", constraintsArr)
  ]
  json.pretty

/--
Low-level unchecked escape hatch: compile raw Clean circuit operations to R1CS
JSON (snarkjs-compatible format). Unlike `TopLevelCircuit`, this does not
enforce soundness or public/private `Assumptions` boundaries.
Returns a pretty-printed JSON string, or an error for invalid prime / limb
settings, invalid input/output/private-input layout, out-of-range variable
indices in assertions, `native` witnesses, lookups, or interactions.

`numPrvInputs` / `privateInputIdx` partition the `numInputs` inputs into public
inputs and private inputs, matching `compileModule` and `compileR1CSBin`.
-/
def compileR1CS (fieldPrime numInputs : ℕ) (inputNames : List String := [])
    (outputVarIdx : List ℕ := []) (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) :
    Except String String := do
  let plan ← prepareCircuitPlan "compileR1CS" fieldPrime numInputs inputNames outputVarIdx ops numWords numPrvInputs privateInputIdx
  let cc ← compileConstraintsFromPlan plan
  pure cc.toJson

/-! ## Binary `.r1cs` encoding (the r1csfile format)

Layout (little-endian throughout), as read by `r1csfile` in snarkjs:

```
"r1cs" magic (4 bytes)  version u32 = 1  nSections u32 = 3
section 1 (header):      n8 u32, prime (n8 bytes), nVars u32, nOutputs u32,
                         nPubInputs u32, nPrvInputs u32, nLabels u64, nConstraints u32
section 2 (constraints): per constraint, three linear combinations A B C;
                         each is a count u32, then (signalIdx u32, coeff n8 bytes)
section 3 (wire2label):  one u64 label per wire (identity here)
```
-/

/-- Append `n` as little-endian `width`-byte integer. -/
private def putNatLE (arr : ByteArray) (width : ℕ) (n : ℕ) : ByteArray :=
  (List.range width).foldl (fun a i => a.push (UInt8.ofNat ((n >>> (8*i)) % 256))) arr

/-- Append `n` as a little-endian u32. -/
private def putUInt32LE (arr : ByteArray) (n : ℕ) : ByteArray :=
  putNatLE arr 4 n

/-- Append `n` as a little-endian u64. -/
private def putUInt64LE (arr : ByteArray) (n : ℕ) : ByteArray :=
  putNatLE arr 8 n

/-- Append a field element as `n8` little-endian bytes of its integer representation. -/
private def putFieldLE (arr : ByteArray) (n8 : ℕ) (x : F) : ByteArray :=
  putNatLE arr n8 (FiniteField.val x)

/-- Append a linear combination: count u32, then (signalIdx u32, coeff n8 bytes) entries. -/
private def linCombToBin (arr : ByteArray) (n8 : ℕ) (lc : List (ℕ × F)) : ByteArray :=
  lc.foldl (fun a (i, c) => putFieldLE (putUInt32LE a i) n8 c) (putUInt32LE arr lc.length)

/-- Append a constraint: three linear combinations A, B, C. -/
private def constraintToBin (arr : ByteArray) (n8 : ℕ) (c : Constraint F) : ByteArray :=
  let (a, b, c') := c
  linCombToBin (linCombToBin (linCombToBin arr n8 a) n8 b) n8 c'

/-- Serialize extracted constraints to the binary `.r1cs` (r1csfile) format. -/
def CompiledConstraints.toBin (cc : CompiledConstraints F) : ByteArray :=
  -- snarkjs's r1csfile builds the field from the prime and reads each
  -- coefficient with that field's byte width (`8·⌈bitLength/64⌉ = 8·abiNumWords`);
  -- both `.r1cs` and `.wasm` derive this from `abiNumWords` so `wtns check`
  -- always agrees even for 33–64-bit primes (e.g. `pSHA256`) or custom `numWords`.
  let n8Bin := 8 * abiNumWords cc.fieldPrime
  -- Header section payload
  let header := ByteArray.empty
  let header := putUInt32LE header n8Bin
  let header := putNatLE header n8Bin cc.fieldPrime
  let header := putUInt32LE header cc.nVars
  let header := putUInt32LE header cc.nOutputs
  let header := putUInt32LE header cc.nPubInputs
  let header := putUInt32LE header cc.nPrvInputs
  let header := putUInt64LE header cc.nVars  -- nLabels
  let header := putUInt32LE header cc.constraints.length
  -- Constraints section payload
  let conSec := cc.constraints.foldl (fun arr c => constraintToBin arr n8Bin c) ByteArray.empty
  -- Wire-to-label section payload: identity map, one u64 label per wire
  let mapSec := (List.range cc.nVars).foldl (fun arr i => putUInt64LE arr i) ByteArray.empty
  -- Assemble: magic, version, nSections, then each section id u32 + size u64 + payload
  let arr := "r1cs".toUTF8
  let arr := putUInt32LE arr 1
  let arr := putUInt32LE arr 3
  let arr := putUInt32LE arr 1 |> fun a => putUInt64LE a header.size |> fun a => a ++ header
  let arr := putUInt32LE arr 2 |> fun a => putUInt64LE a conSec.size |> fun a => a ++ conSec
  putUInt32LE arr 3 |> fun a => putUInt64LE a mapSec.size |> fun a => a ++ mapSec

/--
Low-level unchecked escape hatch: compile raw Clean circuit operations to a
binary `.r1cs` file (the r1csfile format consumed by `snarkjs r1cs info`,
`groth16 setup`, ...). Unlike `TopLevelCircuit`, this does not enforce
soundness or public/private `Assumptions` boundaries.
Returns the raw bytes, or an error for invalid prime / limb settings, invalid
input/output/private-input layout, out-of-range variable indices in assertions,
`native` witnesses, lookups, or interactions.

`numPrvInputs` / `privateInputIdx` partition the `numInputs` inputs into public
inputs and private inputs, matching `compileModule` and `compileR1CS`.
-/
def compileR1CSBin (fieldPrime numInputs : ℕ) (inputNames : List String := [])
    (outputVarIdx : List ℕ := []) (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) :
    Except String ByteArray := do
  let plan ← prepareCircuitPlan "compileR1CSBin" fieldPrime numInputs inputNames outputVarIdx ops numWords numPrvInputs privateInputIdx
  let cc ← compileConstraintsFromPlan plan
  pure cc.toBin

end Backends.Circom
