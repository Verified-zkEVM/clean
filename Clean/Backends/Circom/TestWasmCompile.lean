module

public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Clean.Utils.Field
public import Clean.Utils.FiniteField
public import Clean.Utils.Primes
public import Clean.Utils.PairingPrimes
public import Clean.Specs.Poseidon
public import Clean.Circomlib.Poseidon
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.Bitify2
public import Clean.Circomlib.Sign

public meta import Clean.Backends.Circom.Compile
public meta import Clean.Backends.Circom.R1CS
public meta import Clean.Utils.Field
public meta import Clean.Utils.FiniteField
public meta import Clean.Utils.Primes
public meta import Clean.Utils.PairingPrimes
public meta import Clean.Specs.Poseidon
public meta import Clean.Circomlib.Poseidon
public meta import Clean.Circomlib.Bitify
public meta import Clean.Circomlib.Bitify2
public meta import Clean.Circomlib.Sign

open Clean

@[expose] public section

/-!
# WASM Compiler Tests

Tests for the WASM compiler and R1CS exporter, including negative tests
checking that unsupported constructs are rejected with an error.
Uses `#eval!` so the tests can shell out to `wasm-validate` and `snarkjs`
(depending on both being installed).
-/

open Backends.Circom

namespace TestWasmCompile

/-- Substring check (`String.contains` takes a `Char`, not a substring). -/
def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- Whether a command is on the PATH (`command -v`). -/
def hasCommand (cmd : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
  pure (r.exitCode = 0)

/-- Run `action` if every tool in `tools` is installed, else print SKIP.
    The snarkjs-backed checks need external tools that the CI runner may not
    have; skipping (rather than failing) keeps the suite portable, while CI
    installs the tools so the checks actually run there. -/
def withTools (tools : List String) (action : IO Unit) : IO Unit := do
  let missing ← tools.filterM (fun t => do pure (!(← hasCommand t)))
  if missing.isEmpty then action
  else IO.println s!"SKIP: {tools} not installed ({missing})"

def expectOk (label needle : String) (r : Except String String) : IO Unit :=
  match r with
  | .ok s =>
    if hasSubstr s needle then IO.println s!"OK: {label}"
    else throw <| IO.userError s!"FAIL: {label}: output missing '{needle}'"
  | .error e => throw <| IO.userError s!"FAIL: {label}: unexpected error: {e}"

def expectError (label needle : String) (r : Except String String) : IO Unit :=
  match r with
  | .ok _ => throw <| IO.userError s!"FAIL: {label}: expected an error, got success"
  | .error e =>
    if hasSubstr e needle then IO.println s!"OK: {label}"
    else throw <| IO.userError s!"FAIL: {label}: error '{e}' missing '{needle}'"

/-- Validate a compiled module: write binary, validate with wasm-validate,
    then check wasm2wat output contains the expected substring. -/
def expectBinaryOk (label needle : String) (r : Except String ByteArray) : IO Unit := do
  if !(← hasCommand "wasm-validate") then
    IO.println s!"SKIP: {label} (wasm-validate not installed)"
  else
    match r with
    | .error e => throw <| IO.userError s!"FAIL: {label}: unexpected error: {e}"
    | .ok binary => do
      IO.FS.writeBinFile (System.FilePath.mk s!"/tmp/test_{label.replace " " "_"}.wasm") binary
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[s!"/tmp/test_{label.replace " " "_"}.wasm"] }
      if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: {label}: invalid wasm: {v.stderr}"
      if needle.isEmpty then IO.println s!"OK: {label}"
      else do
        let watOut ← IO.Process.output { cmd := "wasm2wat", args := #[s!"/tmp/test_{label.replace " " "_"}.wasm"] }
        if watOut.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: {label}: wasm2wat failed"
        if hasSubstr watOut.stdout needle then IO.println s!"OK: {label}"
        else throw <| IO.userError s!"FAIL: {label}: output missing '{needle}'"

def expectBinaryError (label needle : String) (r : Except String ByteArray) : IO Unit :=
  match r with
  | .ok _ => throw <| IO.userError s!"FAIL: {label}: expected an error, got success"
  | .error e =>
    if hasSubstr e needle then IO.println s!"OK: {label}"
    else throw <| IO.userError s!"FAIL: {label}: error '{e}' missing '{needle}'"

/-! ## Empty circuits -/

#eval! expectBinaryOk "empty circuit binary validates" "" (compileModule p1009 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectOk "empty circuit R1CS exports" "\"n8\"" (compileR1CS p1009 0 [] [] ([] : List (Operation (F p1009))) 1)

/-! ## numWords validation -/

#eval! expectBinaryError "BN254 with 1 word rejected" "2^32" (compileModule Specs.Poseidon.BN254_PRIME 0 [] [] ([] : List (Operation Specs.Poseidon.F)) 1)
#eval! expectBinaryOk "BN254 with 4 words compiles" "" (compileModule Specs.Poseidon.BN254_PRIME 0 [] [] ([] : List (Operation Specs.Poseidon.F)) 4)

/-! ## Witness arithmetic -/

/-- One input `x`, one witness `w = x + 5`. -/
def addOps : List (Operation (F p1009)) :=
  [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.const 5)]))]

#eval! expectBinaryOk "witness addition compiles" "" (compileModule p1009 1 [] [] addOps 1)

/-- One input `x`, witness `w = x`, assert `w - x = 0`. -/
def assertOps : List (Operation (F p1009)) :=
  [.witness 1 (.ir [] (.lit #v[.expr (.var ⟨0⟩)])),
   .assert (.add (.var ⟨1⟩) (.mul (.const (-1)) (.var ⟨0⟩)))]

#eval! expectOk "assert exports a constraint" "nConstraints"
  (compileR1CS p1009 1 [] [] assertOps 1)

/-! ## Binary .r1cs export (r1csfile format) -/

#eval! withTools ["snarkjs"] do
  let binary ← match compileR1CSBin p1009 1 [] [] assertOps 1 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: compileR1CSBin: {e}"
  let path := "/tmp/test_bin_r1cs.r1cs"
  IO.FS.writeBinFile (System.FilePath.mk path) binary
  let r ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", path] }
  if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: snarkjs r1cs info: {r.stderr}"
  if !hasSubstr r.stdout "# of Constraints: 1" then throw <| IO.userError "FAIL: expected 1 constraint"
  if !hasSubstr r.stdout "# of Wires: 3" then throw <| IO.userError "FAIL: expected 3 wires"
  if !hasSubstr r.stdout "# of Outputs: 0" then throw <| IO.userError "FAIL: expected 0 outputs (none declared)"
  IO.println "OK: binary R1CS validates with snarkjs r1cs info"

/-! ## Unsupported constructs are rejected with errors -/

#eval! expectBinaryError "native witness rejected" "native" (compileModule p1009 0 [] [] ([.witness 1 (.native fun _ => #v[1])] : List (Operation (F p1009))) 1)

#eval! expectBinaryOk "append compiles" "" (compileModule p1009 0 [] [] ([.witness 2 (.ir [] (.append (.lit #v[.const 0]) (.lit #v[.const 1])))] : List (Operation (F p1009))) 1)

#eval! expectBinaryOk "listGet compiles" "" (compileModule p1009 0 [] [] ([.witness 1 (.ir [] (.lit #v[.listGet [.const 0] (.const 0)]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryOk "multi-word val compiles" "" (compileModule Specs.Poseidon.BN254_PRIME 0 [] [] ([.witness 1 (.ir [.letU (.val (.const 1))] (.lit #v[.const 0]))] : List (Operation Specs.Poseidon.F)) 4)

#eval! expectError "R1CS rejects native witness" "native"
  (compileR1CS p1009 0 [] []
    ([.witness 1 (.native fun _ => #v[1])] : List (Operation (F p1009))) 1)

/-! ## let-step indexing: steps don't shift circuit variable indices -/

/-- Two witness ops. The first uses a letF step to compute `x+1` and stores it as output 0.
    The second witnesses a constant. If let-steps shifted circuit variable indices,
    output 0 would be at the wrong local and the assert referencing it would fail
    (or the output store would write the wrong value). -/
def letStepOps : List (Operation (F p1009)) :=
  [.witness 1 (.ir [.letF (.add (.expr (.var ⟨0⟩)) (.const 1))]
                 (.lit #v[.localVar 0])),
   .witness 1 (.ir [] (.lit #v[.const 42])),
   .assert (.add (.var ⟨2⟩) (.mul (.const (-1 : F p1009)) (.var ⟨1⟩)))]

#eval! expectBinaryOk "let-step circuit compiles" "" (compileModule p1009 1 [] [] letStepOps 1)

#eval! expectOk "let-step R1CS exports" "\"nConstraints\""
  (compileR1CS p1009 1 [] [] letStepOps 1)

/-! ## New u64 IR constructors (flt, bit, bitsOf, envRange) -/

/-- Witness program using `BExpr.flt` (field-sorted less-than):
    w = if x < 5 then 1 else 0. -/
def fltOps : List (Operation (F p1009)) :=
  [.witness 1 (.ir [] (.lit #v[
    .ite (.flt (.expr (.var ⟨0⟩)) (.const 5))
      (.const 1) (.const 0)]))]

#eval! expectBinaryOk "flt compiles" "" (compileModule p1009 1 [] [] fltOps 1)

/-- Witness program using `BExpr.bit` (bit test):
    w = if bit 2 of x is set then 1 else 0. -/
def bitOps : List (Operation (F p1009)) :=
  [.witness 1 (.ir [] (.lit #v[
    .ite (.bit (.expr (.var ⟨0⟩)) 2)
      (.const 1) (.const 0)]))]

#eval! expectBinaryOk "bit compiles" "" (compileModule p1009 1 [] [] bitOps 1)

/-- Witness program using `VExpr.bitsOf`: 8 low bits of x. -/
def bitsOfOps : List (Operation (F p1009)) :=
  [.witness 8 (.ir [] (.bitsOf (.expr (.var ⟨0⟩))))]

#eval! expectBinaryOk "bitsOf compiles" "" (compileModule p1009 1 [] [] bitsOfOps 1)

/-- Witness program using `VExpr.envRange`: witness env cells 0..1 (the input twice). -/
def envRangeOps : List (Operation (F p1009)) :=
  [.witness 2 (.ir [] (.envRange 0))]

#eval! expectBinaryOk "envRange compiles" "" (compileModule p1009 1 [] [] envRangeOps 1)

/-! ## Binary path validation with simple circuits -/

#eval! withTools ["wasm-validate"] do
  -- Empty circuit: binary must validate
  let r := compileModule p1009 0 [] [] ([] : List (Operation (F p1009))) 1
  match r with
  | .error e => throw <| IO.userError s!"FAIL empty binary: {e}"
  | .ok binary =>
    IO.FS.writeBinFile (System.FilePath.mk "/tmp/test_bin_empty.wasm") binary
    let v ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/test_bin_empty.wasm"] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL empty validate: {v.stderr}"
    IO.println s!"OK: empty circuit binary validates ({binary.size} bytes)"

#eval! withTools ["wasm-validate"] do
  -- Witness addition circuit (single-word): binary must validate
  let r := compileModule p1009 1 [] [] addOps 1
  match r with
  | .error e => throw <| IO.userError s!"FAIL addOps binary: {e}"
  | .ok binary =>
    IO.FS.writeBinFile (System.FilePath.mk "/tmp/test_bin_addops.wasm") binary
    let v ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/test_bin_addops.wasm"] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL addOps validate: {v.stderr}"
    IO.println s!"OK: addOps circuit binary validates ({binary.size} bytes)"

/-! ## End-to-end: generic Poseidon (1 input) → binary WASM → wasm-validate → snarkjs witness -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  let ops : List (Operation Specs.Poseidon.F) :=
    ((Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2).main
      #v[varFromOffset field 0]).operations 1
  let result := compileModule Specs.Poseidon.BN254_PRIME 1 [] [] ops 4
  match result with
  | .error e => throw <| IO.userError s!"FAIL: Poseidon1: {e}"
  | .ok binary =>
    let wasmPath := "/tmp/poseidon1_e2e.wasm"
    IO.FS.writeBinFile (System.FilePath.mk wasmPath) binary
    -- wasm-validate
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
    -- snarkjs wtns calculate (Poseidon1 of input=0)
    IO.FS.writeFile (System.FilePath.mk "/tmp/poseidon1_input.json") "{\"in\": \"0\"}"
    let snarkOut ← IO.Process.output {
      cmd := "snarkjs", args := #["wtns", "calculate", wasmPath, "/tmp/poseidon1_input.json", "/tmp/poseidon1_witness.wtns"]
    }
    if snarkOut.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: snarkjs: {snarkOut.stderr}"
    -- Verify against Lean ground truth. The Poseidon1 output is circuit
    -- variable 401, represented by signal 402 in the default layout because
    -- signal 0 is the constant wire. It is not the last signal because later
    -- signals are intermediate constraint witnesses.
    -- Ground truths from Specs.PoseidonOptimized.poseidon1Opt:
    --   0 → 19014214495641488759237505126948346942972912379615652741039992445865937985820
    --   1 → 18586133768512220936620570745912940619677854269274689475585506675881198879027
    --   5 → 19065150524771031435284970883882288895168425523179566388456001105768498065277
    let gts := [("0", "19014214495641488759237505126948346942972912379615652741039992445865937985820"),
               ("1", "18586133768512220936620570745912940619677854269274689475585506675881198879027"),
               ("5", "19065150524771031435284970883882288895168425523179566388456001105768498065277")]
    for (input, gt) in gts do
      IO.FS.writeFile (System.FilePath.mk "/tmp/poseidon1_input.json") (String.intercalate "" ["{\"in\": \"", input, "\"}"])
      let r ← IO.Process.output {
        cmd := "snarkjs", args := #["wtns", "calculate", wasmPath, "/tmp/poseidon1_input.json", "/tmp/poseidon1_witness.wtns"]
      }
      if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: snarkjs input={input}: {r.stderr}"
      -- Parse the wtns file: read signal 402 (32 bytes, little-endian), which
      -- corresponds to circuit variable 401.
      let wtnsBytes ← IO.FS.readBinFile (System.FilePath.mk "/tmp/poseidon1_witness.wtns")
      -- wtns layout: "wtns"(4) version(4) nSections(4) id1(4) len1(8) n8(4) prime(n8) nWitnesses(4) id2(4) len2(8) witnesses...
      -- Section 2 header is id2(4)+len2(8), then witness data directly (nWitnesses is in section 1).
      let n8 := 32
      let witnessData := 4+4+4+4+8+4+n8+4+4+8
      let signal402 := wtnsBytes.extract (witnessData + 402*n8) (witnessData + 403*n8)
      -- little-endian u256: byte 0 is the least significant
      let leVal := (List.range signal402.size).foldl (fun acc i => acc * 256 + (signal402.get! (signal402.size - 1 - i)).toNat) 0
      let expected := String.toNat? gt
      match expected with
      | none => throw <| IO.userError "FAIL: bad ground truth"
      | some exp =>
        if leVal ≠ exp then
          throw <| IO.userError s!"FAIL: Poseidon1({input}) = {leVal}, expected {exp}"
        else
          IO.println s!"OK: Poseidon1({input}) matches ground truth"
    IO.println s!"OK: Poseidon1 → wasm-validate + snarkjs (3 inputs verified vs ground truth, {binary.size} bytes WASM)"

/-! ## Audit regression tests (2026-08 audit) -/

/-- Write the input JSON, run `snarkjs wtns calculate`, and parse all witness
    signals from the .wtns file (n8 read from the file header). -/
def witnessFor (wasmPath inputJson : String) : IO (List ℕ) := do
  let inPath := "/tmp/audit_input.json"
  IO.FS.writeFile (System.FilePath.mk inPath) inputJson
  let r ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", wasmPath, inPath, "/tmp/audit_witness.wtns"] }
  if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: snarkjs: {r.stderr}"
  let bytes ← IO.FS.readBinFile (System.FilePath.mk "/tmp/audit_witness.wtns")
  let u32At (off : ℕ) : ℕ := (List.range 4).foldl (fun acc i => acc + (bytes.get! (off + i)).toNat * 256^i) 0
  let n8 := u32At 24
  let nWit := u32At (28 + n8)  -- after n8 u32 + prime (n8 bytes)
  let dataOff := 44 + n8
  (List.range nWit).mapM fun idx =>
    pure <| (List.range n8).foldl (fun acc i => acc * 256 + (bytes.get! (dataOff + idx * n8 + n8 - 1 - i)).toNat) 0

/-- Compile to a wasm file and run snarkjs on the given input JSON. -/
def compileAndWitness (fieldPrime numInputs : ℕ) [Fact fieldPrime.Prime]
    (inputNames : List String) (outputVarIdx : List ℕ)
    (ops : List (Operation (F fieldPrime))) (numWords : ℕ) (path inputJson : String) : IO (List ℕ) := do
  let wasm ← match compileModule fieldPrime numInputs inputNames outputVarIdx ops numWords with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileModule: {e}"
  IO.FS.writeBinFile (System.FilePath.mk path) wasm
  witnessFor path inputJson

/-! ### C1: `a·b === z` asserts keep R1CS signal numbering in sync with the witness -/

#eval! withTools ["snarkjs"] do
  let ops : List (Operation (F p1009)) :=
    [.assert (.add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.mul (.const (-1)) (.var ⟨2⟩)))]
  let r1cs ← match compileR1CS p1009 3 [] [] ops 1 with
    | .ok s => pure s
    | .error e => throw <| IO.userError e
  -- 1 const + 3 inputs + 1 intermediate for a·b.
  if !hasSubstr r1cs "\"nVars\": 5" then throw <| IO.userError "FAIL: C1: expected nVars=5"
  if !hasSubstr r1cs "\"nConstraints\": 2" then throw <| IO.userError "FAIL: C1: expected 2 constraints"
  let wit ← compileAndWitness p1009 3 [] [] ops 1 "/tmp/audit_c1.wasm" "{\"in\": [\"3\", \"4\", \"12\"]}"
  if wit.length ≠ 5 then throw <| IO.userError s!"FAIL: C1: witness length {wit.length} ≠ nVars 5"
  IO.println "OK: C1 a*b === z keeps R1CS numbering in sync"

/-! ### H1: let-step locals sized by the TOTAL step count (not the max) -/

#eval! withTools ["snarkjs"] do
  let stepOps : List (Operation (F p1009)) :=
    (List.range 4).map fun _ =>
      .witness 1 (.ir [.letF (.expr (.var ⟨0⟩))] (.lit #v[.bit (.localVar 0) 0]))
  let wit ← compileAndWitness p1009 1 [] [] stepOps 1 "/tmp/audit_h1.wasm" "{\"in\": [\"5\"]}"
  -- 4 witnesses, each = bit 0 of the input (5 → 1), plus const + input.
  let expected := [1, 5, 1, 1, 1, 1]
  if wit ≠ expected then throw <| IO.userError s!"FAIL: H1: got {wit}, expected {expected}"
  IO.println "OK: H1 scratch region sized by total steps"

/-! ### H2: $fadd carry corner (a_i = b_i = 2^64-1 with carry-in 1) -/

#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  -- mont(x) = 2^128-1 (limbs [2^64-1, 2^64-1, 0, 0]) and
  -- mont(y) = 2^128-2^64+1 (limbs [1, 2^64-1, 0, 0]): limb 1 of $fadd hits the
  -- a = b = 2^64-1, carry-in 1 corner.
  let rInv := Nat.gcdA (2^256) p % p  -- R⁻¹ mod p (Bézout coefficient)
  let x := (((2^128 : ℕ) - 1) * rInv) % p
  let y := (((2^128 : ℕ) - (2^64 : ℕ) + 1) * rInv) % p
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))]))]
  let wit ← compileAndWitness p 2 [] [] ops 4 "/tmp/audit_h2.wasm"
    (String.intercalate "" ["{\"in\": [\"", toString x, "\", \"", toString y, "\"]}"])
  let expected := (x + y) % p
  if wit.getD 3 0 ≠ expected then
    throw <| IO.userError s!"FAIL: H2: got signal 3 = {wit.getD 3 0}, expected {expected}"
  IO.println "OK: H2 $fadd carry corner"

/-! ### H3: nested flt inside a multi-word comparison operand -/

#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 1 (.ir [] (.lit #v[
      .ite (.flt (.expr (.var ⟨0⟩)) (.ite (.flt (.expr (.var ⟨1⟩)) (.const 5)) (.const 1) (.const 0)))
        (.const 1) (.const 0)]))]
  -- x=0, y=3: inner flt(3,5) = 1 → inner ite = 1 → outer flt(0,1) = 1 → w = 1.
  let wit ← compileAndWitness p 2 [] [] ops 4 "/tmp/audit_h3.wasm" "{\"in\": [\"0\", \"3\"]}"
  if wit.getD 3 0 ≠ 1 then throw <| IO.userError s!"FAIL: H3: got signal 3 = {wit.getD 3 0}, expected 1"
  IO.println "OK: H3 nested flt does not clobber the outer capture"

/-! ### H4: multi-word feq emits valid WASM -/

#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 1 (.ir [] (.lit #v[.ite (.feq (.expr (.var ⟨0⟩)) (.const 1)) (.const 7) (.const 8)]))]
  let wit1 ← compileAndWitness p 1 [] [] ops 4 "/tmp/audit_h4.wasm" "{\"in\": \"1\"}"
  let wit2 ← compileAndWitness p 1 [] [] ops 4 "/tmp/audit_h4b.wasm" "{\"in\": \"2\"}"
  if wit1.getD 2 0 ≠ 7 then throw <| IO.userError s!"FAIL: H4: feq(x,1) for x=1 gave {wit1.getD 2 0}, expected 7"
  if wit2.getD 2 0 ≠ 8 then throw <| IO.userError s!"FAIL: H4: feq(x,1) for x=2 gave {wit2.getD 2 0}, expected 8"
  IO.println "OK: H4 multi-word feq validates and computes"

/-! ### H5: listGet index survives an `.ite` element (single-word) -/

#eval! withTools ["snarkjs"] do
  let ops : List (Operation (F p1009)) :=
    [.witness 1 (.ir [] (.lit #v[
      .listGet [.ite (.lt (.const 0) (.const 1)) (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩)), .const 7] (.const 0)]))]
  -- Element 0 = ite(true, x0, x1) = x0; index 0 selects it.
  let wit ← compileAndWitness p1009 2 [] [] ops 1 "/tmp/audit_h5.wasm" "{\"in\": [\"5\", \"6\"]}"
  if wit.getD 3 0 ≠ 5 then throw <| IO.userError s!"FAIL: H5: got signal 3 = {wit.getD 3 0}, expected 5"
  IO.println "OK: H5 listGet index survives ite elements"

/-! ### H6: multi-word listGet selector is in Montgomery form -/

#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 1 (.ir [] (.lit #v[.listGet [.expr (.var ⟨0⟩), .const 7] (.const 0)]))]
  let wit ← compileAndWitness p 1 [] [] ops 4 "/tmp/audit_h6.wasm" "{\"in\": \"5\"}"
  if wit.getD 2 0 ≠ 5 then throw <| IO.userError s!"FAIL: H6: got signal 2 = {wit.getD 2 0}, expected 5"
  IO.println "OK: H6 multi-word listGet selects in Montgomery form"

/-! ### D1: strict input names reject unknown keys (like circom) -/

#eval! withTools ["snarkjs"] do
  let ops : List (Operation (F p1009)) :=
    [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))]))]
  let wasm ← match compileModule p1009 2 ["a", "b"] [] ops 1 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileModule: {e}"
  let path := "/tmp/audit_d1.wasm"
  IO.FS.writeBinFile (System.FilePath.mk path) wasm
  -- Standard circom format works: one key per input.
  let wit ← witnessFor path "{\"a\": \"3\", \"b\": \"4\"}"
  if wit.getD 3 0 ≠ 7 then throw <| IO.userError s!"FAIL: D1: w = {wit.getD 3 0}, expected 7"
  -- A misspelled key must be rejected ("Signal not found").
  IO.FS.writeFile (System.FilePath.mk "/tmp/audit_typo.json") "{\"a\": \"3\", \"typo\": \"4\"}"
  let r ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", path, "/tmp/audit_typo.json", "/tmp/audit_witness.wtns"] }
  if r.exitCode = 0 then throw <| IO.userError "FAIL: D1: unknown input key silently accepted"
  IO.println "OK: D1 strict input names reject unknown keys"

/-! ### D2: outputs-first layout puts the output at signal 1 -/

#eval! withTools ["snarkjs"] do
  let ops : List (Operation (F p1009)) :=
    [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.const 5)]))]
  let r1cs ← match compileR1CS p1009 1 ["x"] [1] ops 1 with
    | .ok s => pure s
    | .error e => throw <| IO.userError e
  if !hasSubstr r1cs "\"nOutputs\": 1" then throw <| IO.userError "FAIL: D2: nOutputs != 1"
  let wit ← compileAndWitness p1009 1 ["x"] [1] ops 1 "/tmp/audit_d2.wasm" "{\"x\": \"5\"}"
  -- Outputs-first: signal 1 = w (= 10), signal 2 = x (= 5).
  if wit.getD 1 0 ≠ 10 then throw <| IO.userError s!"FAIL: D2: output signal 1 = {wit.getD 1 0}, expected 10"
  if wit.getD 2 0 ≠ 5 then throw <| IO.userError s!"FAIL: D2: input signal 2 = {wit.getD 2 0}, expected 5"
  IO.println "OK: D2 outputs-first layout"

/-! ### Performance regression tests -/

-- These compile large flat operation lists. Before the fixes they were
-- quadratic: accumulating instructions with `acc ++ chunk` re-copied the
-- whole prefix per witness op (2.6s for a 2000-op circuit, 3.6s after a
-- reviewer "fixed" it), and the Keccak-shaped 3000-element mapRange was
-- similarly dominated by the O(n^2) layout. The `Num2Bits 128` circuit
-- below hung entirely (interrupted after 6 minutes): its `e2 + e2` power
-- accumulator shared one expression subtree, and expression flattening is a
-- structural recursion, so the sum blew up to 2^128 visits. Post-fix all of
-- these complete in well under a second per element; the tests assert
-- completion only, and print the elapsed milliseconds for the record.

-- `Num2Bits.main` needs `[Fact p.Prime] [Fact (p > 2)]`; the prime fact comes
-- from `Clean.Utils.Primes`, but no `> 2` instance exists for `p1009`.
instance : Fact (p1009 > 2) := ⟨by native_decide⟩

#eval! ((do
  let ops : List (Operation (F p1009)) :=
    List.replicate 2000 (.witness 1 (.ir [] (.lit #v[.const 0])))
  let t0 ← IO.monoMsNow
  let r := compileModule p1009 0 [] [] ops 1
  let t1 ← IO.monoMsNow
  match r with
  | .ok _ => IO.println s!"OK: 2000 witness ops compile to WASM ({t1 - t0} ms)"
  | .error e => throw <| IO.userError s!"FAIL: 2000 witness ops compileModule: {e}") : IO Unit)

#eval! ((do
  let ops : List (Operation (F p1009)) :=
    List.replicate 2000 (.witness 1 (.ir [] (.lit #v[.const 0])))
  let t0 ← IO.monoMsNow
  let r := compileR1CS p1009 0 [] [] ops 1
  let t1 ← IO.monoMsNow
  match r with
  | .ok _ => IO.println s!"OK: 2000 witness ops export R1CS ({t1 - t0} ms)"
  | .error e => throw <| IO.userError s!"FAIL: 2000 witness ops compileR1CS: {e}") : IO Unit)

#eval! ((do
  -- Keccak-shaped: one 3000-element mapRange witness (with 3000 witness
  -- cells), as produced by multi-limb gadgets.
  let ops : List (Operation (F p1009)) :=
    [.witness 3000 (.ir [] (.mapRange 3000 (.const 0)))]
  let t0 ← IO.monoMsNow
  let r := compileModule p1009 0 [] [] ops 1
  let t1 ← IO.monoMsNow
  match r with
  | .ok _ => IO.println s!"OK: 3000-element mapRange compiles ({t1 - t0} ms)"
  | .error e => throw <| IO.userError s!"FAIL: 3000-element mapRange compileModule: {e}") : IO Unit)

#eval! ((do
  -- Num2Bits 128: the power-of-two accumulator (`e2 * 2`) is a chain of 128
  -- multiplications, so both the WASM and the R1CS paths stay linear.
  let ops : List (Operation (F p1009)) := (Circomlib.Num2Bits.main 128 (varFromOffset field 0)).operations 1
  let t0 ← IO.monoMsNow
  let r := compileModule p1009 0 [] [] ops 1
  let t1 ← IO.monoMsNow
  match r with
  | .ok _ => IO.println s!"OK: Num2Bits 128 compiles to WASM ({t1 - t0} ms)"
  | .error e => throw <| IO.userError s!"FAIL: Num2Bits 128 compileModule: {e}"
  let t2 ← IO.monoMsNow
  let r := compileR1CS p1009 0 [] [] ops 1
  let t3 ← IO.monoMsNow
  match r with
  | .ok _ => IO.println s!"OK: Num2Bits 128 exports R1CS ({t3 - t2} ms)"
  | .error e => throw <| IO.userError s!"FAIL: Num2Bits 128 compileR1CS: {e}") : IO Unit)

/-! ## BLS12-381 (255-bit scalar field, numWords = 4) end-to-end verification -/

#eval! expectBinaryError "BLS12-381 with 1 word rejected" "2^32"
  (compileModule pBLS12_381 0 [] [] ([] : List (Operation (F pBLS12_381))) 1)
#eval! expectBinaryError "BLS12-381 with 3 words rejected" "4"
  (compileModule pBLS12_381 0 [] [] ([] : List (Operation (F pBLS12_381))) 3)
#eval! expectBinaryOk "BLS12-381 with 4 words compiles" ""
  (compileModule pBLS12_381 0 [] [] ([] : List (Operation (F pBLS12_381))) 4)

/-! ### BLS12-381 `flt`, `feq`, `bit 254` around `2^254` and `r - 1` -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  let ops : List (Operation (F pBLS12_381)) :=
    [.witness 3 (.ir [] (.lit #v[
      .ite (.flt (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))) (.const 1) (.const 0),
      .ite (.feq (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))) (.const 1) (.const 0),
      .bit (.expr (.var ⟨0⟩)) 254]))]
  let wasmPath := "/tmp/bls_cmp_bit254.wasm"
  let wasm ← match compileModule p 2 ["a", "b"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 cmp/bit254: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
  if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
  let cases : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (2^254 - 1, 2^254,     1, 0, 0),
    (2^254,     2^254,     0, 1, 1),
    (2^254,     p - 1,     1, 0, 1),
    (p - 1,     2^254,     0, 0, 1),
    (p - 1,     p - 1,     0, 1, 1)
  ]
  for (a, b, expLt, expEq, expBit) in cases do
    let wit ← witnessFor wasmPath
      (Lean.Json.mkObj [("a", Lean.Json.str (toString a)), ("b", Lean.Json.str (toString b))]).compress
    if wit.getD 3 99 ≠ expLt || wit.getD 4 99 ≠ expEq || wit.getD 5 99 ≠ expBit then
      throw <| IO.userError s!"FAIL: BLS12-381 cmp/bit254 ({a}, {b}): got [{wit.getD 3 99}, {wit.getD 4 99}, {wit.getD 5 99}], expected [{expLt}, {expEq}, {expBit}]"
  IO.println "OK: BLS12-381 flt, feq, bit 254 verified around 2^254 and r - 1"

/-! ### BLS12-381 `Num2Bits_strict` / `AliasCheck` / `Sign` (255-bit odd width) -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  let ops : List (Operation (F pBLS12_381)) :=
    (Circomlib.Num2Bits_strict.circuit255.main (varFromOffset field 0)).operations 1
  let wasmPath := "/tmp/bls_num2bits_strict.wasm"
  let r1csPath := "/tmp/bls_num2bits_strict.r1cs"
  let wasm ← match compileModule p 1 ["in"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Num2Bits_strict wasm: {e}"
  let r1cs ← match compileR1CSBin p 1 ["in"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Num2Bits_strict r1cs: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  IO.FS.writeBinFile (System.FilePath.mk r1csPath) r1cs
  let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
  if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
  let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
  if info.exitCode ≠ 0 || !hasSubstr info.stdout "bls12-381" then
    throw <| IO.userError s!"FAIL: snarkjs r1cs info: {info.stdout} {info.stderr}"
  for x in [0, 2^254 - 1, 2^254, 2^254 + 12345, p - 1] do
    let wit ← witnessFor wasmPath (Lean.Json.mkObj [("in", Lean.Json.str (toString x))]).compress
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, "/tmp/audit_witness.wtns"] }
    if chk.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL: BLS12-381 Num2Bits_strict wtns check for x={x}: {chk.stdout} {chk.stderr}"
    -- Signals 2..256 are the 255 output bits (signal 0 = 1, signal 1 = input).
    let gotBits := (List.range 255).map fun i => wit.getD (2 + i) 99
    let expBits := (List.range 255).map fun i => (x >>> i) % 2
    if gotBits ≠ expBits then
      throw <| IO.userError s!"FAIL: BLS12-381 Num2Bits_strict bits mismatch for x={x}"
  IO.println "OK: BLS12-381 Num2Bits_strict (255-bit + AliasCheck) verified via wasm-validate + snarkjs wtns check"

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  -- Feed an arbitrary 255-bit vector into `AliasCheck.circuit255` by witnessing the
  -- 128 low bits and 127 high bits from two field inputs `(lo, hi)` (staying well
  -- within WASM's 1000-parameter FuncType limit). No extra constraints are added, so
  -- the R1CS contains only `AliasCheck.circuit255`'s constraints.
  let aliasCheckFromHalves (lo hi : Expression (F pBLS12_381)) :
      Circuit (F pBLS12_381) Unit := do
    let loBits ← witnessVector 128 (lo.bits 128)
    let hiBits ← witnessVector 127 (hi.bits 127)
    Circomlib.AliasCheck.circuit255 (loBits.append hiBits)
  let ops : List (Operation (F pBLS12_381)) :=
    (aliasCheckFromHalves (varFromOffset field 0) (varFromOffset field 1)).operations 2
  let wasmPath := "/tmp/bls_aliascheck255.wasm"
  let r1csPath := "/tmp/bls_aliascheck255.r1cs"
  let wasm ← match compileModule p 2 ["lo", "hi"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck wasm: {e}"
  let r1cs ← match compileR1CSBin p 2 ["lo", "hi"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck r1cs: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  IO.FS.writeBinFile (System.FilePath.mk r1csPath) r1cs
  let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
  if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
  let halvesJson (x : ℕ) : String :=
    (Lean.Json.mkObj [
      ("lo", Lean.Json.str (toString (x % 2^128))),
      ("hi", Lean.Json.str (toString (x / 2^128)))
    ]).compress
  let checkWitnessBits (label : String) (x : ℕ) (wit : List ℕ) : IO Unit := do
    -- Signal 0 = 1, signal 1 = lo, signal 2 = hi, signals 3..257 = the 255 bits.
    let gotBits := (List.range 255).map fun i => wit.getD (3 + i) 99
    let expBits := (List.range 255).map fun i => (x >>> i) % 2
    if gotBits ≠ expBits then
      throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck witness bit encoding mismatch for {label}"
  -- Canonical boundary: p - 1 must pass R1CS check.
  let okWit ← witnessFor wasmPath (halvesJson (p - 1))
  checkWitnessBits "p - 1" (p - 1) okWit
  let okChk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, "/tmp/audit_witness.wtns"] }
  if okChk.exitCode ≠ 0 then
    throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck rejected canonical p - 1: {okChk.stdout} {okChk.stderr}"
  -- Negative R1CS checks: bit vectors encoding p and 2^255 - 1 must be rejected.
  for (label, badVal) in [("pBLS12_381", p), ("2^255 - 1", 2^255 - 1)] do
    let badWit ← witnessFor wasmPath (halvesJson badVal)
    checkWitnessBits label badVal badWit
    let badChk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, "/tmp/audit_witness.wtns"] }
    if badChk.exitCode = 0 then
      throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck unexpectedly accepted {label}"
  IO.println "OK: BLS12-381 AliasCheck (255-bit) accepts p - 1 and rejects p and 2^255 - 1 in snarkjs wtns check"

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  let half := (p - 1) / 2
  -- Compose Num2Bits_strict (255-bit) -> Sign (255-bit) and Bits2Num_strict (255-bit)
  -- from a single field input x, exercising all four 255-bit gadgets end-to-end.
  let signRoundtrip (x : Expression (F pBLS12_381)) :
      Circuit (F pBLS12_381) (Expression (F pBLS12_381) × Expression (F pBLS12_381)) := do
    let bits ← Circomlib.Num2Bits_strict.circuit255 x
    let sgn ← Circomlib.Sign.circuit255 bits
    let back ← Circomlib.Bits2Num_strict.circuit255 bits
    return (sgn, back)
  let ((sgnVar, backVar), ops) := signRoundtrip (varFromOffset field 0) 1
  let sgnIdx ← match sgnVar with
    | .var v => pure v.index
    | _ => throw <| IO.userError "FAIL: BLS12-381 signRoundtrip: Sign output is not a circuit variable"
  let backIdx ← match backVar with
    | .var v => pure v.index
    | _ => throw <| IO.userError "FAIL: BLS12-381 signRoundtrip: Bits2Num_strict output is not a circuit variable"
  let wasmPath := "/tmp/bls_sign_bits2num255.wasm"
  let r1csPath := "/tmp/bls_sign_bits2num255.r1cs"
  let wasm ← match compileModule p 1 ["in"] [sgnIdx, backIdx] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Sign/Bits2Num_strict wasm: {e}"
  let r1cs ← match compileR1CSBin p 1 ["in"] [sgnIdx, backIdx] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Sign/Bits2Num_strict r1cs: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  IO.FS.writeBinFile (System.FilePath.mk r1csPath) r1cs
  let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
  if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
  for (x, expSign) in [(0, 0), (half, 0), (half + 1, 1), (2^254, 1), (p - 1, 1)] do
    let wit ← witnessFor wasmPath (Lean.Json.mkObj [("in", Lean.Json.str (toString x))]).compress
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, "/tmp/audit_witness.wtns"] }
    if chk.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL: BLS12-381 Sign/Bits2Num_strict wtns check for x={x}: {chk.stdout} {chk.stderr}"
    if wit.getD 1 99 ≠ expSign then
      throw <| IO.userError s!"FAIL: BLS12-381 Sign({x}) = {wit.getD 1 99}, expected {expSign}"
    let gotBack := wit.getD 2 (p + 1)
    if gotBack ≠ x then
      throw <| IO.userError s!"FAIL: BLS12-381 Bits2Num_strict(Num2Bits_strict({x})) = {gotBack}, expected {x}"
  IO.println "OK: BLS12-381 Sign & Bits2Num_strict (255-bit) verified around (r-1)/2, 2^254, and r-1"

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  let ops : List (Operation (F pBLS12_381)) :=
    ((Circomlib.Num2BitsNeg.circuit (p := pBLS12_381) 64
      (lt_trans (by decide : 2^64 < 2^254) (Fact.out (p := pBLS12_381 > 2^254)))).main
      (varFromOffset field 0)).operations 1
  let wasmPath := "/tmp/bls_num2bitsneg64.wasm"
  let r1csPath := "/tmp/bls_num2bitsneg64.r1cs"
  let wasm ← match compileModule p 1 ["in"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Num2BitsNeg 64 wasm: {e}"
  let r1cs ← match compileR1CSBin p 1 ["in"] [] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Num2BitsNeg 64 r1cs: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  IO.FS.writeBinFile (System.FilePath.mk r1csPath) r1cs
  let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
  if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
  for x in [0, 1, 42, 2^64 - 1] do
    let wit ← witnessFor wasmPath (Lean.Json.mkObj [("in", Lean.Json.str (toString x))]).compress
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, "/tmp/audit_witness.wtns"] }
    if chk.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL: BLS12-381 Num2BitsNeg 64 wtns check for x={x}: {chk.stdout} {chk.stderr}"
    -- Signals 2..65 are the 64 output bits (signal 0 = 1, signal 1 = input).
    let gotBits := (List.range 64).map fun i => wit.getD (2 + i) 99
    let expBits := (List.range 64).map fun i => ((2^64 - x) >>> i) % 2
    if gotBits ≠ expBits then
      throw <| IO.userError s!"FAIL: BLS12-381 Num2BitsNeg 64 bits mismatch for x={x}"
  IO.println "OK: BLS12-381 Num2BitsNeg 64 verified via wasm-validate + snarkjs wtns calculate + wtns check"

/-! ### End-to-end: BLS12-381 Poseidon → WASM + R1CS → wasm-validate → snarkjs wtns calculate + r1cs info + wtns check -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  let ops : List (Operation (F pBLS12_381)) :=
    (Circomlib.Poseidon.BLS12_381.Poseidon2.circuit.main
      #v[varFromOffset field 0, varFromOffset field 1]).operations 2
  -- State width 3, nPartial = 56: local witnesses = 32*3 + 56*7 + 1 = 489, local output = 488, offset 2 → var 490.
  let outVar := 490
  let wasmPath := "/tmp/poseidon2_bls12_381_e2e.wasm"
  let r1csPath := "/tmp/poseidon2_bls12_381_e2e.r1cs"
  let wasm ← match compileModule p 2 ["in0", "in1"] [outVar] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2 wasm: {e}"
  let r1cs ← match compileR1CSBin p 2 ["in0", "in1"] [outVar] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2 r1cs: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  IO.FS.writeBinFile (System.FilePath.mk r1csPath) r1cs
  let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
  if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
  let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
  if info.exitCode ≠ 0 || !hasSubstr info.stdout "bls12-381" then
    throw <| IO.userError s!"FAIL: snarkjs r1cs info: {info.stdout} {info.stderr}"
  let cases : List (ℕ × ℕ) := [(1, 2), (0, 0), (p - 1, 2^254)]
  for (x0, x1) in cases do
    let wit ← witnessFor wasmPath
      (Lean.Json.mkObj [("in0", Lean.Json.str (toString x0)), ("in1", Lean.Json.str (toString x1))]).compress
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, "/tmp/audit_witness.wtns"] }
    if chk.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2 wtns check ({x0}, {x1}): {chk.stdout} {chk.stderr}"
    let expected := ZMod.val <| Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.BLS12_381.params_t3
      #v[(x0 : F pBLS12_381), (x1 : F pBLS12_381)]
    let gotOut := wit.getD 1 (p + 1)
    if gotOut ≠ expected then
      throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2({x0}, {x1}) = {gotOut}, expected {expected}"
  IO.println s!"OK: BLS12-381 Poseidon2 → wasm-validate + snarkjs r1cs info + wtns check (3 inputs verified, {wasm.size} bytes WASM)"

/-! ### BLS12-381 snarkjs Groth16 setup/prove/verify smoke test -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := pBLS12_381
  let mulAddBLS (a b : Expression (F pBLS12_381)) : Circuit (F pBLS12_381) (Expression (F pBLS12_381)) := do
    let w ← witness (.expr (a * b + 5))
    w === a * b + 5
    return w
  let ops := (mulAddBLS (varFromOffset field 0) (varFromOffset field 1)).operations 2
  let wasmPath := "/tmp/bls_groth16_smoke.wasm"
  let r1csPath := "/tmp/bls_groth16_smoke.r1cs"
  let inPath := "/tmp/bls_groth16_input.json"
  let wtnsPath := "/tmp/bls_groth16_witness.wtns"
  let ptau0 := "/tmp/bls_groth16_pot5_0.ptau"
  let ptauF := "/tmp/bls_groth16_pot5_final.ptau"
  let zkey0Path := "/tmp/bls_groth16_0.zkey"
  let zkeyPath := "/tmp/bls_groth16.zkey"
  let vkeyPath := "/tmp/bls_groth16_vkey.json"
  let proofPath := "/tmp/bls_groth16_proof.json"
  let pubPath := "/tmp/bls_groth16_public.json"
  let wasm ← match compileModule p 2 ["a", "b"] [2] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 groth16 wasm: {e}"
  let r1cs ← match compileR1CSBin p 2 ["a", "b"] [2] ops 4 with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"FAIL: BLS12-381 groth16 r1cs: {e}"
  IO.FS.writeBinFile (System.FilePath.mk wasmPath) wasm
  IO.FS.writeBinFile (System.FilePath.mk r1csPath) r1cs
  let runSnark (args : Array String) : IO Unit := do
    let r ← IO.Process.output { cmd := "snarkjs", args }
    if r.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL: snarkjs {args}: {r.stdout} {r.stderr}"
  let removeIfExists (path : String) : IO Unit := do
    try IO.FS.removeFile (System.FilePath.mk path) catch _ => pure ()
  for f in [ptau0, ptauF, zkey0Path, zkeyPath, vkeyPath, proofPath, pubPath] do
    removeIfExists f
  let a := 2^254 + 7
  let b := p - 3
  IO.FS.writeFile (System.FilePath.mk inPath)
    (Lean.Json.mkObj [("a", Lean.Json.str (toString a)), ("b", Lean.Json.str (toString b))]).compress
  runSnark #["wtns", "calculate", wasmPath, inPath, wtnsPath]
  runSnark #["wtns", "check", r1csPath, wtnsPath]
  runSnark #["powersoftau", "new", "bls12381", "5", ptau0]
  runSnark #["powersoftau", "prepare", "phase2", ptau0, ptauF]
  runSnark #["groth16", "setup", r1csPath, ptauF, zkey0Path]
  runSnark #["zkey", "contribute", zkey0Path, zkeyPath, "-e=clean-ci-test"]
  runSnark #["zkey", "export", "verificationkey", zkeyPath, vkeyPath]
  runSnark #["groth16", "prove", zkeyPath, wtnsPath, proofPath, pubPath]
  runSnark #["groth16", "verify", vkeyPath, pubPath, proofPath]
  let pubJson ← IO.FS.readFile (System.FilePath.mk pubPath)
  let expectedOut := (a * b + 5) % p
  if !hasSubstr pubJson (toString expectedOut) then
    throw <| IO.userError s!"FAIL: BLS12-381 groth16 public.json missing expected output {expectedOut}: {pubJson}"
  IO.println "OK: BLS12-381 Groth16 setup → prove → verify smoke test passed"

end TestWasmCompile
