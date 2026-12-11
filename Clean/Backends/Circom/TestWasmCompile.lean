module

public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Clean.Backends.Circom.TopLevel
public import Clean.Utils.Field
public import Clean.Utils.FiniteField
public import Clean.Utils.Primes
public import Clean.Utils.PairingPrimes
public import Clean.Specs.Poseidon
public import Clean.Circomlib.Poseidon
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.Bitify2
public import Clean.Circomlib.Sign
public import Clean.Gadgets.Boolean
public import Clean.Gadgets.Equality
public import Clean.Gadgets.SHA256.SHA256Compress
public import CompPoly.Fields.BLS12_381

public meta import Clean.Backends.Circom.Compile
public meta import Clean.Backends.Circom.R1CS
public meta import Clean.Backends.Circom.TopLevel
public meta import Clean.Utils.Field
public meta import Clean.Utils.FiniteField
public meta import Clean.Utils.Primes
public meta import Clean.Utils.PairingPrimes
public meta import Clean.Specs.Poseidon
public meta import Clean.Circomlib.Poseidon
public meta import Clean.Circomlib.Bitify
public meta import Clean.Circomlib.Bitify2
public meta import Clean.Circomlib.Sign
public meta import Clean.Gadgets.Boolean
public meta import Clean.Gadgets.Equality
public meta import Clean.Gadgets.SHA256.SHA256Compress
public meta import CompPoly.Fields.BLS12_381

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

/-- Run `action` with a fresh per-process unique temporary directory, removing it
    in `finally` so concurrent test runs never race on shared `/tmp` paths. -/
def withTempDir {α : Type} (tag : String) (action : String → IO α) : IO α := do
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let dir := s!"/tmp/clean_circom_{tag}_{pid}_{ts}"
  IO.FS.createDirAll (System.FilePath.mk dir)
  try
    action dir
  finally
    try IO.FS.removeDirAll (System.FilePath.mk dir) catch _ => pure ()

/-- Validate a compiled module: write binary, validate with wasm-validate,
    then check wasm2wat output contains the expected substring. -/
def expectBinaryOk (label needle : String) (r : Except String ByteArray) : IO Unit := do
  if !(← hasCommand "wasm-validate") then
    IO.println s!"SKIP: {label} (wasm-validate not installed)"
  else
    match r with
    | .error e => throw <| IO.userError s!"FAIL: {label}: unexpected error: {e}"
    | .ok binary => withTempDir "binok" fun dir => do
      let path := s!"{dir}/mod.wasm"
      IO.FS.writeBinFile (System.FilePath.mk path) binary
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
      if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: {label}: invalid wasm: {v.stderr}"
      if needle.isEmpty then IO.println s!"OK: {label}"
      else do
        let watOut ← IO.Process.output { cmd := "wasm2wat", args := #[path] }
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

/-! ## `fieldPrime` / `numWords` / `defaultNumWords` validation -/

#eval! expectBinaryError "BN254 with 1 word rejected" "2^32" (compileModule Specs.Poseidon.BN254_PRIME 0 [] [] ([] : List (Operation Specs.Poseidon.F)) 1)
#eval! expectError "R1CS BN254 with 1 word rejected" "2^32" (compileR1CS Specs.Poseidon.BN254_PRIME 0 [] [] ([] : List (Operation Specs.Poseidon.F)) 1)
#eval! expectBinaryError "R1CSBin BN254 with 1 word rejected" "2^32" (compileR1CSBin Specs.Poseidon.BN254_PRIME 0 [] [] ([] : List (Operation Specs.Poseidon.F)) 1)
#eval! expectBinaryOk "BN254 with 4 words compiles" "" (compileModule Specs.Poseidon.BN254_PRIME 0 [] [] ([] : List (Operation Specs.Poseidon.F)) 4)

-- Reject fieldPrime < 2, fieldPrime != FiniteField.size F, and even multi-word primes.
#eval! expectBinaryError "fieldPrime=0 rejected by compileModule" "at least 2" (compileModule 0 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectBinaryError "fieldPrime=1 rejected by compileModule" "at least 2" (compileModule 1 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectError "fieldPrime=0 rejected by compileR1CS" "at least 2" (compileR1CS 0 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectBinaryError "fieldPrime=1 rejected by compileR1CSBin" "at least 2" (compileR1CSBin 1 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectBinaryError "mismatched fieldPrime rejected by compileModule" "does not match field size" (compileModule 1013 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectError "mismatched fieldPrime rejected by compileR1CS" "does not match field size" (compileR1CS 1013 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! expectBinaryError "mismatched fieldPrime rejected by compileR1CSBin" "does not match field size" (compileR1CSBin 1013 0 [] [] ([] : List (Operation (F p1009))) 1)
#eval! do
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  expectBinaryError "even multi-word prime p=2 nw=2 rejected by compileModule" "odd prime"
    (compileModule 2 0 [] [] ([] : List (Operation (F 2))) 2)
  expectError "even multi-word prime p=2 nw=2 rejected by compileR1CS" "odd prime"
    (compileR1CS 2 0 [] [] ([] : List (Operation (F 2))) 2)
  expectBinaryError "even multi-word prime p=2 nw=2 rejected by compileR1CSBin" "odd prime"
    (compileR1CSBin 2 0 [] [] ([] : List (Operation (F 2))) 2)
#eval! expectBinaryError "numWords=0 rejected by compileModule" "insufficient" (compileModule p1009 0 [] [] ([] : List (Operation (F p1009))) 0)
#eval! expectError "numWords=0 rejected by compileR1CS" "insufficient" (compileR1CS p1009 0 [] [] ([] : List (Operation (F p1009))) 0)

-- `defaultNumWords` boundary values across 32-, 33-, 64-, and 256-bit primes.
#eval! ((do
  let cases : List (String × ℕ × ℕ) :=
    [ ("2^32 - 5",   2^32 - 5,   1),
      ("2^32 + 15",  2^32 + 15,  2),
      ("2^64 - 59",  2^64 - 59,  2),
      ("2^256 - 189", 2^256 - 189, 4) ]
  for (label, p, expected) in cases do
    let got := defaultNumWords p
    if got ≠ expected then
      throw <| IO.userError s!"FAIL defaultNumWords({label}) = {got}, expected {expected}"
  IO.println "OK: defaultNumWords boundary values (2^32-5, 2^32+15, 2^64-59, 2^256-189)") : IO Unit)

-- Data segment offset in [2^31, 2^32) uses valid signed-i32 SLEB128 encoding.
#eval! withTools ["wasm-validate"] do
  withTempDir "high_data" fun dir => do
    let offset := 2^31 + 16
    let expectedConst ← match Binary.encodeInstr ByteArray.empty (fun _ => .error "unused") [] (.const .i32 offset) with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"FAIL encodeInstr i32.const: {e}"
    let directConst := Binary.putI32Const ByteArray.empty offset
    if directConst ≠ expectedConst then
      throw <| IO.userError "FAIL: putI32Const disagrees with encodeInstr (.const .i32)"
    let bin ← match Binary.Module.toBinary { memoryPages := 1, dataSegments := [(offset, [1, 2, 3])] } with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"FAIL toBinary high data offset: {e}"
    let path := s!"{dir}/high_data_offset.wasm"
    IO.FS.writeBinFile path bin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
    if v.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL high data segment offset wasm-validate: {v.stderr}"
    IO.println "OK: data segment offset >= 2^31 encodes valid signed i32.const and validates"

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
  withTempDir "bin_r1cs" fun dir => do
    let binary ← match compileR1CSBin p1009 1 [] [] assertOps 1 with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"FAIL: compileR1CSBin: {e}"
    let path := s!"{dir}/circuit.r1cs"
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

/-! ## Compile-time bounds, step-sort, and inner-expression checks -/

#eval! expectBinaryError "out-of-range FExpr.localVar rejected" "out of range"
  (compileModule p1009 0 [] [] ([.witness 1 (.ir [] (.lit #v[.localVar 0]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "out-of-range U64Expr.localVar rejected" "out of range"
  (compileModule p1009 0 [] [] ([.witness 1 (.ir [] (.lit #v[.ofU64 (.localVar 0)]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "ill-sorted FExpr.localVar on letU rejected" "defined by letU"
  (compileModule p1009 0 [] [] ([.witness 1 (.ir [.letU (.const 7)] (.lit #v[.localVar 0]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "ill-sorted U64Expr.localVar on letF rejected" "defined by letF"
  (compileModule p1009 0 [] [] ([.witness 1 (.ir [.letF (.const 7)] (.lit #v[.ofU64 (.localVar 0)]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "stale localVar from previous witness op rejected" "out of range"
  (compileModule p1009 0 [] []
    ([.witness 1 (.ir [.letF (.const 7)] (.lit #v[.localVar 0])),
      .witness 1 (.ir [] (.lit #v[.localVar 0]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "out-of-range Expression.var in witness rejected" "out of range"
  (compileModule p1009 1 [] [] ([.witness 1 (.ir [] (.lit #v[.expr (.var ⟨5⟩)]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "out-of-range Expression.var in assert rejected by compileModule" "out of range"
  (compileModule p1009 1 [] [] ([.assert (.var ⟨5⟩)] : List (Operation (F p1009))) 1)

#eval! expectError "out-of-range Expression.var in assert rejected by compileR1CS" "out of range"
  (compileR1CS p1009 1 [] [] ([.assert (.var ⟨5⟩)] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "out-of-range VExpr.envRange rejected" "exceeds circuit variable count"
  (compileModule p1009 1 [] [] ([.witness 2 (.ir [] (.envRange 2))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "BExpr.bit out-of-width still rejects dataGet" "dataGet"
  (compileModule p1009 0 [] []
    ([.witness 1 (.ir [] (.lit #v[.ite (.bit (.dataGet "k" 1 (.const 0) ⟨0, by omega⟩) 128) (.const 1) (.const 0)]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "BExpr.bit out-of-width still rejects hintGet" "hintGet"
  (compileModule p1009 0 [] []
    ([.witness 1 (.ir [] (.lit #v[.ite (.bit (.hintGet "k" 1 (.const 0) ⟨0, by omega⟩) 128) (.const 1) (.const 0)]))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "mapRange 0 still rejects dataGet" "dataGet"
  (compileModule p1009 0 [] []
    ([.witness 0 (.ir [] (.mapRange 0 (.dataGet "k" 1 (.const 0) ⟨0, by omega⟩)))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "mapRange 0 still rejects hintGet" "hintGet"
  (compileModule p1009 0 [] []
    ([.witness 0 (.ir [] (.mapRange 0 (.hintGet "k" 1 (.const 0) ⟨0, by omega⟩)))] : List (Operation (F p1009))) 1)

#eval! expectBinaryError "mapRange 0 still rejects nested listGet" "nested listGet"
  (compileModule p1009 0 [] []
    ([.witness 0 (.ir [] (.mapRange 0 (.listGet [.listGet [.const 1] (.const 0)] (.const 0))))] : List (Operation (F p1009))) 1)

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
  withTempDir "bin_empty" fun dir => do
    -- Empty circuit: binary must validate
    let r := compileModule p1009 0 [] [] ([] : List (Operation (F p1009))) 1
    match r with
    | .error e => throw <| IO.userError s!"FAIL empty binary: {e}"
    | .ok binary =>
      let path := s!"{dir}/empty.wasm"
      IO.FS.writeBinFile (System.FilePath.mk path) binary
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
      if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL empty validate: {v.stderr}"
      IO.println s!"OK: empty circuit binary validates ({binary.size} bytes)"

#eval! withTools ["wasm-validate"] do
  withTempDir "bin_addops" fun dir => do
    -- Witness addition circuit (single-word): binary must validate
    let r := compileModule p1009 1 [] [] addOps 1
    match r with
    | .error e => throw <| IO.userError s!"FAIL addOps binary: {e}"
    | .ok binary =>
      let path := s!"{dir}/addops.wasm"
      IO.FS.writeBinFile (System.FilePath.mk path) binary
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
      if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL addOps validate: {v.stderr}"
      IO.println s!"OK: addOps circuit binary validates ({binary.size} bytes)"

/-! ## End-to-end: generic Poseidon (1 input) → binary WASM → wasm-validate → snarkjs witness -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "poseidon1_e2e" fun dir => do
    let ops : List (Operation Specs.Poseidon.F) :=
      ((Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2).main
        #v[varFromOffset field 0]).operations 1
    let result := compileModule Specs.Poseidon.BN254_PRIME 1 [] [] ops 4
    match result with
    | .error e => throw <| IO.userError s!"FAIL: Poseidon1: {e}"
    | .ok binary =>
      let wasmPath := s!"{dir}/poseidon1.wasm"
      let inPath := s!"{dir}/input.json"
      let wtnsPath := s!"{dir}/witness.wtns"
      IO.FS.writeBinFile (System.FilePath.mk wasmPath) binary
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
      if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
      let gts := [("0", "19014214495641488759237505126948346942972912379615652741039992445865937985820"),
                 ("1", "18586133768512220936620570745912940619677854269274689475585506675881198879027"),
                 ("5", "19065150524771031435284970883882288895168425523179566388456001105768498065277")]
      for (input, gt) in gts do
        IO.FS.writeFile (System.FilePath.mk inPath) (String.intercalate "" ["{\"in\": \"", input, "\"}"])
        let r ← IO.Process.output {
          cmd := "snarkjs", args := #["wtns", "calculate", wasmPath, inPath, wtnsPath]
        }
        if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: snarkjs input={input}: {r.stderr}"
        -- Read signal 402 (32 bytes, little-endian), corresponding to circuit variable 401.
        let wtnsBytes ← IO.FS.readBinFile (System.FilePath.mk wtnsPath)
        let n8 := 32
        let witnessData := 4+4+4+4+8+4+n8+4+4+8
        let signal402 := wtnsBytes.extract (witnessData + 402*n8) (witnessData + 403*n8)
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

/-- Write the input JSON, run `snarkjs wtns calculate` writing to `wtnsPath`
    (or a fresh temp file when `none`), and parse all witness signals from the
    `.wtns` file (`n8` read from header). -/
def witnessFor (wasmPath inputJson : String) (wtnsPath : Option String := none) : IO (List ℕ) :=
  withTempDir "wtns" fun tmpDir => do
    let inPath := s!"{tmpDir}/input.json"
    let outWtns := wtnsPath.getD s!"{tmpDir}/witness.wtns"
    IO.FS.writeFile (System.FilePath.mk inPath) inputJson
    let r ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", wasmPath, inPath, outWtns] }
    if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: snarkjs: {r.stderr}"
    let bytes ← IO.FS.readBinFile (System.FilePath.mk outWtns)
    let u32At (off : ℕ) : ℕ := (List.range 4).foldl (fun acc i => acc + (bytes.get! (off + i)).toNat * 256^i) 0
    let n8 := u32At 24
    let nWit := u32At (28 + n8)  -- after n8 u32 + prime (n8 bytes)
    let dataOff := 44 + n8
    (List.range nWit).mapM fun idx =>
      pure <| (List.range n8).foldl (fun acc i => acc * 256 + (bytes.get! (dataOff + idx * n8 + n8 - 1 - i)).toNat) 0

/-- Verify binary `.r1cs` and `.wtns` headers (`n8`, `prime`, `nVars`) match and
    that every R1CS constraint `A·w * B·w ≡ C·w (mod prime)` holds. Used for
    non-pairing primes like `pSHA256` where `snarkjs wtns check` rejects unknown
    curves in `getCurveFromR`, while still exercising `snarkjs wtns calculate` and
    `snarkjs r1cs info`. -/
def checkBinR1csWtns (r1csPath wtnsPath : String) (expectedN8 : ℕ) : IO Unit := do
  let js := "
const fs = require('node:fs');
const [r1csPath, wtnsPath, expectedN8Str] = process.argv.slice(1);
const expectedN8 = Number(expectedN8Str);
function readLE(buf, off, len) {
  let v = 0n;
  for (let i = len - 1; i >= 0; i--) v = (v << 8n) | BigInt(buf[off + i]);
  return v;
}
const rb = fs.readFileSync(r1csPath);
const wb = fs.readFileSync(wtnsPath);
if (rb.subarray(0, 4).toString() !== 'r1cs') throw Error('bad r1cs magic');
if (wb.subarray(0, 4).toString() !== 'wtns') throw Error('bad wtns magic');
let pos = 12, rSec = {};
for (let i = 0; i < rb.readUInt32LE(8); i++) {
  const id = rb.readUInt32LE(pos); pos += 4;
  const sz = Number(rb.readBigUInt64LE(pos)); pos += 8;
  rSec[id] = rb.subarray(pos, pos + sz); pos += sz;
}
const hdr = rSec[1];
const rN8 = hdr.readUInt32LE(0);
const rPrime = readLE(hdr, 4, rN8);
const rNVars = hdr.readUInt32LE(4 + rN8);
const rNConstraints = hdr.readUInt32LE(4 + rN8 + 24);
pos = 12; let wSec = {};
for (let i = 0; i < wb.readUInt32LE(8); i++) {
  const id = wb.readUInt32LE(pos); pos += 4;
  const sz = Number(wb.readBigUInt64LE(pos)); pos += 8;
  wSec[id] = wb.subarray(pos, pos + sz); pos += sz;
}
const wN8 = wSec[1].readUInt32LE(0);
const wPrime = readLE(wSec[1], 4, wN8);
const wNVars = wSec[1].readUInt32LE(4 + wN8);
if (rN8 !== expectedN8) throw Error(`r1cs n8=${rN8} != expected ${expectedN8}`);
if (wN8 !== rN8) throw Error(`n8 mismatch: r1cs=${rN8}, wtns=${wN8}`);
if (wPrime !== rPrime) throw Error(`prime mismatch: r1cs=${rPrime}, wtns=${wPrime}`);
if (wNVars !== rNVars) throw Error(`nVars mismatch: r1cs=${rNVars}, wtns=${wNVars}`);
const wit = new Array(wNVars);
for (let i = 0; i < wNVars; i++) wit[i] = readLE(wSec[2], i * wN8, wN8);
const con = rSec[2];
let cp = 0;
const readLC = () => {
  const n = con.readUInt32LE(cp); cp += 4;
  let acc = 0n;
  for (let j = 0; j < n; j++) {
    const idx = con.readUInt32LE(cp); cp += 4;
    const coeff = readLE(con, cp, rN8); cp += rN8;
    acc = (acc + coeff * wit[idx]) % rPrime;
  }
  return acc;
};
for (let i = 0; i < rNConstraints; i++) {
  const a = readLC(), b = readLC(), c = readLC();
  if ((a * b) % rPrime !== c) throw Error(`constraint ${i} failed`);
}
"
  let r ← IO.Process.output { cmd := "node", args := #["-e", js, r1csPath, wtnsPath, toString expectedN8] }
  if r.exitCode ≠ 0 then
    throw <| IO.userError s!"FAIL checkBinR1csWtns ({r1csPath}): {r.stderr}"

/-- Compile to a temporary wasm file and run snarkjs on the given input JSON. -/
def compileAndWitness (fieldPrime numInputs : ℕ) [Fact fieldPrime.Prime]
    (inputNames : List String) (outputVarIdx : List ℕ)
    (ops : List (Operation (F fieldPrime))) (numWords : ℕ) (inputJson : String) : IO (List ℕ) :=
  withTempDir "caw" fun dir => do
    let wasm ← match compileModule fieldPrime numInputs inputNames outputVarIdx ops numWords with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"compileModule: {e}"
    let path := s!"{dir}/circuit.wasm"
    IO.FS.writeBinFile (System.FilePath.mk path) wasm
    witnessFor path inputJson

/-! ### C1: `a·b === z` asserts keep R1CS signal numbering in sync with the witness -/

#eval! withTools ["snarkjs"] do
  let ops : List (Operation (F p1009)) :=
    [.assert (.add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.mul (.const (-1)) (.var ⟨2⟩)))]
  let r1cs ← match compileR1CS p1009 3 [] [] ops 1 with
    | .ok s => pure s
    | .error e => throw <| IO.userError e
  -- 1 const + 3 inputs; symbolic product absorption keeps `a·b === z` to 1 row and 0 intermediates.
  if !hasSubstr r1cs "\"nVars\": 4" then throw <| IO.userError s!"FAIL: C1: expected nVars=4, got:\n{r1cs}"
  if !hasSubstr r1cs "\"nConstraints\": 1" then throw <| IO.userError s!"FAIL: C1: expected 1 constraint, got:\n{r1cs}"
  let wit ← compileAndWitness p1009 3 [] [] ops 1 "{\"in\": [\"3\", \"4\", \"12\"]}"
  if wit.length ≠ 4 then throw <| IO.userError s!"FAIL: C1: witness length {wit.length} ≠ nVars 4"
  -- Multi-product assert `a·b + c·d === z` allocates 1 intermediate wire and stays in sync.
  let ops2 : List (Operation (F p1009)) :=
    [.assert (.add (.add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.mul (.var ⟨2⟩) (.var ⟨3⟩)))
                   (.mul (.const (-1)) (.var ⟨4⟩)))]
  let r1cs2 ← match compileR1CS p1009 5 [] [] ops2 1 with
    | .ok s => pure s
    | .error e => throw <| IO.userError e
  if !hasSubstr r1cs2 "\"nVars\": 7" then throw <| IO.userError s!"FAIL: C1b: expected nVars=7, got:\n{r1cs2}"
  if !hasSubstr r1cs2 "\"nConstraints\": 2" then throw <| IO.userError s!"FAIL: C1b: expected 2 constraints, got:\n{r1cs2}"
  let wit2 ← compileAndWitness p1009 5 [] [] ops2 1 "{\"in\": [\"3\", \"4\", \"5\", \"6\", \"42\"]}"
  if wit2.length ≠ 7 then throw <| IO.userError s!"FAIL: C1b: witness length {wit2.length} ≠ nVars 7"
  IO.println "OK: C1 single- & multi-product asserts keep R1CS numbering in sync"

/-! ### H1: let-step locals sized by the TOTAL step count (not the max) -/

#eval! withTools ["snarkjs"] do
  let stepOps : List (Operation (F p1009)) :=
    (List.range 4).map fun _ =>
      .witness 1 (.ir [.letF (.expr (.var ⟨0⟩))] (.lit #v[.bit (.localVar 0) 0]))
  let wit ← compileAndWitness p1009 1 [] [] stepOps 1 "{\"in\": [\"5\"]}"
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
  let wit ← compileAndWitness p 2 [] [] ops 4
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
  let wit ← compileAndWitness p 2 [] [] ops 4 "{\"in\": [\"0\", \"3\"]}"
  if wit.getD 3 0 ≠ 1 then throw <| IO.userError s!"FAIL: H3: got signal 3 = {wit.getD 3 0}, expected 1"
  IO.println "OK: H3 nested flt does not clobber the outer capture"

/-! ### H4: multi-word feq emits valid WASM -/

#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 1 (.ir [] (.lit #v[.ite (.feq (.expr (.var ⟨0⟩)) (.const 1)) (.const 7) (.const 8)]))]
  let wit1 ← compileAndWitness p 1 [] [] ops 4 "{\"in\": \"1\"}"
  let wit2 ← compileAndWitness p 1 [] [] ops 4 "{\"in\": \"2\"}"
  if wit1.getD 2 0 ≠ 7 then throw <| IO.userError s!"FAIL: H4: feq(x,1) for x=1 gave {wit1.getD 2 0}, expected 7"
  if wit2.getD 2 0 ≠ 8 then throw <| IO.userError s!"FAIL: H4: feq(x,1) for x=2 gave {wit2.getD 2 0}, expected 8"
  IO.println "OK: H4 multi-word feq validates and computes"

/-! ### H5: listGet index survives an `.ite` element (single-word) -/

#eval! withTools ["snarkjs"] do
  let ops : List (Operation (F p1009)) :=
    [.witness 1 (.ir [] (.lit #v[
      .listGet [.ite (.lt (.const 0) (.const 1)) (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩)), .const 7] (.const 0)]))]
  -- Element 0 = ite(true, x0, x1) = x0; index 0 selects it.
  let wit ← compileAndWitness p1009 2 [] [] ops 1 "{\"in\": [\"5\", \"6\"]}"
  if wit.getD 3 0 ≠ 5 then throw <| IO.userError s!"FAIL: H5: got signal 3 = {wit.getD 3 0}, expected 5"
  IO.println "OK: H5 listGet index survives ite elements"

/-! ### H6: multi-word listGet selector is in Montgomery form -/

#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 1 (.ir [] (.lit #v[.listGet [.expr (.var ⟨0⟩), .const 7] (.const 0)]))]
  let wit ← compileAndWitness p 1 [] [] ops 4 "{\"in\": \"5\"}"
  if wit.getD 2 0 ≠ 5 then throw <| IO.userError s!"FAIL: H6: got signal 2 = {wit.getD 2 0}, expected 5"
  IO.println "OK: H6 multi-word listGet selects in Montgomery form"

/-! ### D1: strict input names reject unknown keys (like circom) -/

#eval! withTools ["snarkjs"] do
  withTempDir "audit_d1" fun dir => do
    let ops : List (Operation (F p1009)) :=
      [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))]))]
    let wasm ← match compileModule p1009 2 ["a", "b"] [] ops 1 with
      | .ok b => pure b
      | .error e => throw <| IO.userError s!"compileModule: {e}"
    let path := s!"{dir}/circuit.wasm"
    IO.FS.writeBinFile (System.FilePath.mk path) wasm
    -- Standard circom format works: one key per input.
    let wit ← witnessFor path "{\"a\": \"3\", \"b\": \"4\"}"
    if wit.getD 3 0 ≠ 7 then throw <| IO.userError s!"FAIL: D1: w = {wit.getD 3 0}, expected 7"
    -- A misspelled key must be rejected ("Signal not found").
    let typoPath := s!"{dir}/typo.json"
    let wtnsPath := s!"{dir}/typo.wtns"
    IO.FS.writeFile (System.FilePath.mk typoPath) "{\"a\": \"3\", \"typo\": \"4\"}"
    let r ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", path, typoPath, wtnsPath] }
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
  let wit ← compileAndWitness p1009 1 ["x"] [1] ops 1 "{\"x\": \"5\"}"
  -- Outputs-first: signal 1 = w (= 10), signal 2 = x (= 5).
  if wit.getD 1 0 ≠ 10 then throw <| IO.userError s!"FAIL: D2: output signal 1 = {wit.getD 1 0}, expected 10"
  if wit.getD 2 0 ≠ 5 then throw <| IO.userError s!"FAIL: D2: input signal 2 = {wit.getD 2 0}, expected 5"
  IO.println "OK: D2 outputs-first layout"

/-! ### Performance regression tests -/

-- Compile large flat operation lists to guard linear-time lowering (CodeBuilder
-- O(1) consing, O(1) signal layout lookup, and linear expression chains such as
-- `e2 * 2` in `Num2Bits 128`).

-- `Num2Bits.main` needs `[Fact p.Prime] [Fact (p > 2)]`; the prime fact comes
-- from `Clean.Utils.Primes`, so we supply `p1009 > 2` here.
instance : Fact (p1009 > 2) := ⟨by unfold p1009; decide⟩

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
  let r := compileModule p1009 1 [] [] ops 1
  let t1 ← IO.monoMsNow
  match r with
  | .ok _ => IO.println s!"OK: Num2Bits 128 compiles to WASM ({t1 - t0} ms)"
  | .error e => throw <| IO.userError s!"FAIL: Num2Bits 128 compileModule: {e}"
  let t2 ← IO.monoMsNow
  let r := compileR1CS p1009 1 [] [] ops 1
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
  withTempDir "bls_cmp" fun dir => do
    let p := pBLS12_381
    let ops : List (Operation (F pBLS12_381)) :=
      [.witness 3 (.ir [] (.lit #v[
        .ite (.flt (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))) (.const 1) (.const 0),
        .ite (.feq (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))) (.const 1) (.const 0),
        .bit (.expr (.var ⟨0⟩)) 254]))]
    let wasmPath := s!"{dir}/bls_cmp_bit254.wasm"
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
  withTempDir "bls_n2bs" fun dir => do
    let p := pBLS12_381
    let ops : List (Operation (F pBLS12_381)) :=
      (Circomlib.Num2Bits_strict.circuit255.main (varFromOffset field 0)).operations 1
    let wasmPath := s!"{dir}/bls_num2bits_strict.wasm"
    let r1csPath := s!"{dir}/bls_num2bits_strict.r1cs"
    let wtnsPath := s!"{dir}/witness.wtns"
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
      let wit ← witnessFor wasmPath (Lean.Json.mkObj [("in", Lean.Json.str (toString x))]).compress (some wtnsPath)
      let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
      if chk.exitCode ≠ 0 then
        throw <| IO.userError s!"FAIL: BLS12-381 Num2Bits_strict wtns check for x={x}: {chk.stdout} {chk.stderr}"
      -- Signals 2..256 are the 255 output bits (signal 0 = 1, signal 1 = input).
      let gotBits := (List.range 255).map fun i => wit.getD (2 + i) 99
      let expBits := (List.range 255).map fun i => (x >>> i) % 2
      if gotBits ≠ expBits then
        throw <| IO.userError s!"FAIL: BLS12-381 Num2Bits_strict bits mismatch for x={x}"
    IO.println "OK: BLS12-381 Num2Bits_strict (255-bit + AliasCheck) verified via wasm-validate + snarkjs wtns check"

#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "bls_alias" fun dir => do
    let p := pBLS12_381
    -- Feed an arbitrary 255-bit vector into `AliasCheck.circuit255` by witnessing the
    -- 128 low bits and 127 high bits from two field inputs `(lo, hi)`. No extra
    -- constraints are added, so the R1CS contains only `AliasCheck.circuit255`'s constraints.
    let aliasCheckFromHalves (lo hi : Expression (F pBLS12_381)) :
        Circuit (F pBLS12_381) Unit := do
      let loBits ← witnessVector 128 (lo.bits 128)
      let hiBits ← witnessVector 127 (hi.bits 127)
      Circomlib.AliasCheck.circuit255 (loBits.append hiBits)
    let ops : List (Operation (F pBLS12_381)) :=
      (aliasCheckFromHalves (varFromOffset field 0) (varFromOffset field 1)).operations 2
    let wasmPath := s!"{dir}/bls_aliascheck255.wasm"
    let r1csPath := s!"{dir}/bls_aliascheck255.r1cs"
    let wtnsPath := s!"{dir}/witness.wtns"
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
    let okWit ← witnessFor wasmPath (halvesJson (p - 1)) (some wtnsPath)
    checkWitnessBits "p - 1" (p - 1) okWit
    let okChk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
    if okChk.exitCode ≠ 0 then
      throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck rejected canonical p - 1: {okChk.stdout} {okChk.stderr}"
    -- Negative R1CS checks: bit vectors encoding p and 2^255 - 1 must be rejected.
    for (label, badVal) in [("pBLS12_381", p), ("2^255 - 1", 2^255 - 1)] do
      let badWit ← witnessFor wasmPath (halvesJson badVal) (some wtnsPath)
      checkWitnessBits label badVal badWit
      let badChk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
      if badChk.exitCode = 0 then
        throw <| IO.userError s!"FAIL: BLS12-381 AliasCheck unexpectedly accepted {label}"
    IO.println "OK: BLS12-381 AliasCheck (255-bit) accepts p - 1 and rejects p and 2^255 - 1 in snarkjs wtns check"

#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "bls_sign" fun dir => do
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
    let wasmPath := s!"{dir}/bls_sign_bits2num255.wasm"
    let r1csPath := s!"{dir}/bls_sign_bits2num255.r1cs"
    let wtnsPath := s!"{dir}/witness.wtns"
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
      let wit ← witnessFor wasmPath (Lean.Json.mkObj [("in", Lean.Json.str (toString x))]).compress (some wtnsPath)
      let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
      if chk.exitCode ≠ 0 then
        throw <| IO.userError s!"FAIL: BLS12-381 Sign/Bits2Num_strict wtns check for x={x}: {chk.stdout} {chk.stderr}"
      if wit.getD 1 99 ≠ expSign then
        throw <| IO.userError s!"FAIL: BLS12-381 Sign({x}) = {wit.getD 1 99}, expected {expSign}"
      let gotBack := wit.getD 2 (p + 1)
      if gotBack ≠ x then
        throw <| IO.userError s!"FAIL: BLS12-381 Bits2Num_strict(Num2Bits_strict({x})) = {gotBack}, expected {x}"
    IO.println "OK: BLS12-381 Sign & Bits2Num_strict (255-bit) verified around (r-1)/2, 2^254, and r-1"

#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "bls_n2bneg" fun dir => do
    let p := pBLS12_381
    let ops : List (Operation (F pBLS12_381)) :=
      ((Circomlib.Num2BitsNeg.circuit (p := pBLS12_381) 64
        (lt_trans (by decide : 2^64 < 2^254) (Fact.out (p := pBLS12_381 > 2^254)))).main
        (varFromOffset field 0)).operations 1
    let wasmPath := s!"{dir}/bls_num2bitsneg64.wasm"
    let r1csPath := s!"{dir}/bls_num2bitsneg64.r1cs"
    let wtnsPath := s!"{dir}/witness.wtns"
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
      let wit ← witnessFor wasmPath (Lean.Json.mkObj [("in", Lean.Json.str (toString x))]).compress (some wtnsPath)
      let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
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
  withTempDir "bls_poseidon2" fun dir => do
    let p := pBLS12_381
    let compiled ← match (TopLevelCircuit.ofPublic Circomlib.Poseidon.BLS12_381.Poseidon2.circuit).compile
        { inputNames := ["in0", "in1"] } with
      | .ok c => pure c
      | .error e => throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2 compile: {e}"
    let wasmPath := s!"{dir}/poseidon2_bls12_381.wasm"
    let r1csPath := s!"{dir}/poseidon2_bls12_381.r1cs"
    let wtnsPath := s!"{dir}/witness.wtns"
    IO.FS.writeBinFile (System.FilePath.mk wasmPath) compiled.wasm
    IO.FS.writeBinFile (System.FilePath.mk r1csPath) compiled.r1csBin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL: wasm-validate: {v.stderr}"
    let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
    if info.exitCode ≠ 0 || !hasSubstr info.stdout "bls12-381" then
      throw <| IO.userError s!"FAIL: snarkjs r1cs info: {info.stdout} {info.stderr}"
    let cases : List (ℕ × ℕ) := [(1, 2), (0, 0), (p - 1, 2^254)]
    for (x0, x1) in cases do
      let wit ← witnessFor wasmPath
        (Lean.Json.mkObj [("in0", Lean.Json.str (toString x0)), ("in1", Lean.Json.str (toString x1))]).compress
        (some wtnsPath)
      let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
      if chk.exitCode ≠ 0 then
        throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2 wtns check ({x0}, {x1}): {chk.stdout} {chk.stderr}"
      let expected := ZMod.val <| Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.BLS12_381.params_t3
        #v[(x0 : F pBLS12_381), (x1 : F pBLS12_381)]
      let gotOut := wit.getD 1 (p + 1)
      if gotOut ≠ expected then
        throw <| IO.userError s!"FAIL: BLS12-381 Poseidon2({x0}, {x1}) = {gotOut}, expected {expected}"
    IO.println s!"OK: BLS12-381 Poseidon2 → wasm-validate + snarkjs r1cs info + wtns check (3 inputs verified, {compiled.wasm.size} bytes WASM)"

/-! ### BLS12-381 snarkjs Groth16 setup/prove/verify smoke test -/

#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "bls_groth16" fun dir => do
    let p := pBLS12_381
    let mulAddBLS (a b : Expression (F pBLS12_381)) : Circuit (F pBLS12_381) (Expression (F pBLS12_381)) := do
      let w ← witness (.expr (a * b + 5))
      w === a * b + 5
      return w
    let ops := (mulAddBLS (varFromOffset field 0) (varFromOffset field 1)).operations 2
    let wasmPath := s!"{dir}/circuit.wasm"
    let r1csPath := s!"{dir}/circuit.r1cs"
    let inPath := s!"{dir}/input.json"
    let wtnsPath := s!"{dir}/witness.wtns"
    let ptau0 := s!"{dir}/pot5_0.ptau"
    let ptauF := s!"{dir}/pot5_final.ptau"
    let zkey0Path := s!"{dir}/circuit_0.zkey"
    let zkeyPath := s!"{dir}/circuit.zkey"
    let vkeyPath := s!"{dir}/vkey.json"
    let proofPath := s!"{dir}/proof.json"
    let pubPath := s!"{dir}/public.json"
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

/-! ## Private inputs (`nPrvInputs`) tests -/

/- Negative validation checks for private-input and input-name parameters. -/
#eval! expectBinaryError "numPrvInputs > numInputs rejected" "exceeds"
  (compileModule p1009 1 [] [] addOps 1 (numPrvInputs := 2))

#eval! expectBinaryError "privateInputIdx out of range rejected" "outside valid range"
  (compileModule p1009 1 [] [] addOps 1 (privateInputIdx := [1]))

#eval! expectBinaryError "duplicate privateInputIdx rejected" "duplicate"
  (compileModule p1009 2 [] [] ([] : List (Operation (F p1009))) 1 (privateInputIdx := [0, 0]))

#eval! expectBinaryError "conflicting numPrvInputs and privateInputIdx rejected" "conflicts"
  (compileModule p1009 2 [] [] ([] : List (Operation (F p1009))) 1 (numPrvInputs := 2) (privateInputIdx := [1]))

#eval! expectBinaryError "duplicate inputNames rejected" "duplicate"
  (compileModule p1009 2 ["a", "a"] [] ([] : List (Operation (F p1009))) 1)

/- Private inputs in both JSON and binary `.r1cs` (tail split + reordered split,
   both strict named inputs and lenient mode), verified with `snarkjs r1cs info`,
   `wtns calculate`, and `wtns check`. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "prv_io" fun dir => do
    let p := Specs.Poseidon.BN254_PRIME
    -- w = a * b + 5, assert w === a * b + 5; 2 inputs (var 0 = a, var 1 = b), output = var 2.
    let ops : List (Operation Specs.Poseidon.F) :=
      [.witness 1 (.ir [] (.lit #v[.add (.mul (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))) (.const 5)])),
       .assert (.add (.var ⟨2⟩) (.mul (.const (-1)) (.add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.const 5))))]
    -- 1. Tail private input: var 0 public ("pub"), var 1 private ("priv").
    let json ← match compileR1CS p 2 ["pub", "priv"] [2] ops 4 (numPrvInputs := 1) with
      | .ok s => pure s | .error e => throw <| IO.userError s!"FAIL prv json: {e}"
    if !hasSubstr json "\"nOutputs\": 1" then throw <| IO.userError "FAIL prv json: nOutputs != 1"
    if !hasSubstr json "\"nPubInputs\": 1" then throw <| IO.userError "FAIL prv json: nPubInputs != 1"
    if !hasSubstr json "\"nPrvInputs\": 1" then throw <| IO.userError "FAIL prv json: nPrvInputs != 1"
    let r1csBin ← match compileR1CSBin p 2 ["pub", "priv"] [2] ops 4 (numPrvInputs := 1) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL prv r1csBin: {e}"
    let wasm ← match compileModule p 2 ["pub", "priv"] [2] ops 4 (numPrvInputs := 1) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL prv wasm: {e}"
    let wasmPath := s!"{dir}/prv_tail.wasm"
    let r1csPath := s!"{dir}/prv_tail.r1cs"
    let wtnsPath := s!"{dir}/prv_tail.wtns"
    IO.FS.writeBinFile wasmPath wasm
    IO.FS.writeBinFile r1csPath r1csBin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL prv wasm-validate: {v.stderr}"
    let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
    if info.exitCode ≠ 0 then throw <| IO.userError s!"FAIL prv r1cs info: {info.stderr}"
    if !hasSubstr info.stdout "# of Outputs: 1" then throw <| IO.userError s!"FAIL prv info outputs: {info.stdout}"
    if !hasSubstr info.stdout "# of Public Inputs: 1" then throw <| IO.userError s!"FAIL prv info pub: {info.stdout}"
    if !hasSubstr info.stdout "# of Private Inputs: 1" then throw <| IO.userError s!"FAIL prv info prv: {info.stdout}"
    let wit ← witnessFor wasmPath "{\"pub\": \"3\", \"priv\": \"4\"}" (some wtnsPath)
    let wchk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
    if wchk.exitCode ≠ 0 then throw <| IO.userError s!"FAIL prv wtns check: {wchk.stderr}"
    -- Layout: [1, out=17, pub=3, priv=4] (product `a * b` is absorbed with no intermediate)
    if wit ≠ [1, 17, 3, 4] then throw <| IO.userError s!"FAIL prv tail witness: {wit}"
    -- 2. Reordered private input: var 0 is private, var 1 is public (both strict & lenient).
    let r1csReord ← match compileR1CSBin p 2 [] [2] ops 4 (privateInputIdx := [0]) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL prv reord r1csBin: {e}"
    let wasmLenient ← match compileModule p 2 [] [2] ops 4 (privateInputIdx := [0]) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL prv reord lenient wasm: {e}"
    let wasmStrict ← match compileModule p 2 ["priv", "pub"] [2] ops 4 (privateInputIdx := [0]) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL prv reord strict wasm: {e}"
    let r1csReordPath := s!"{dir}/prv_reord.r1cs"
    let wasmLenPath := s!"{dir}/prv_reord_lenient.wasm"
    let wasmStrPath := s!"{dir}/prv_reord_strict.wasm"
    let wtnsReordPath := s!"{dir}/prv_reord.wtns"
    IO.FS.writeBinFile r1csReordPath r1csReord
    IO.FS.writeBinFile wasmLenPath wasmLenient
    IO.FS.writeBinFile wasmStrPath wasmStrict
    let v2 ← IO.Process.output { cmd := "wasm-validate", args := #[wasmLenPath] }
    if v2.exitCode ≠ 0 then throw <| IO.userError s!"FAIL prv reord lenient validate: {v2.stderr}"
    -- var 0 = 4 (private -> signal 3), var 1 = 3 (public -> signal 2), out = 17 (signal 1)
    let witLen ← witnessFor wasmLenPath "{\"in\": [\"4\", \"3\"]}"
    if witLen ≠ [1, 17, 3, 4] then throw <| IO.userError s!"FAIL prv reord lenient witness: {witLen}"
    let witStr ← witnessFor wasmStrPath "{\"priv\": \"4\", \"pub\": \"3\"}" (some wtnsReordPath)
    if witStr ≠ [1, 17, 3, 4] then throw <| IO.userError s!"FAIL prv reord strict witness: {witStr}"
    let wchk2 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csReordPath, wtnsReordPath] }
    if wchk2.exitCode ≠ 0 then throw <| IO.userError s!"FAIL prv reord wtns check: {wchk2.stderr}"
    IO.println "OK: private inputs (tail & reordered, strict & lenient) pass r1cs info + wtns check"

/-! ## `TopLevelCircuit` compilation + Groth16 private-input verification -/

/-- Idiomatic `TopLevelCircuit` over any prime field: `out = pub * priv + 5`
    with explicit `(field, field)` public/private boundary. -/
def mulAddTop (p : ℕ) [Fact p.Prime] : TopLevelCircuit (F p) field field field where
  main := fun (pub, prv) => do
    let w <== pub * prv + 5
    return w
  Spec := fun pub prv out => out = pub * prv + 5
  soundness := by
    circuit_proof_start
    subst h_input
    simp_all
  completeness := by
    circuit_proof_start
    simp_all

/-- Idiomatic `TopLevelCircuit` wrapping BN254 Poseidon2 with 1 public and 1 private input. -/
def poseidon2PrivateTop : TopLevelCircuit Specs.Poseidon.F field field field where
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

/-- `TopLevelCircuit` enforcing in-circuit booleanity on a private input.
    `TopLevelCircuit` prevents assuming `IsBool` or `Normalized` on private inputs in
    `soundness` (e.g., `TopLevelCircuit.ofPrivate` cannot accept an unconstrained gadget
    like `SHA256.CompressBlock.circuit` whose `Assumptions` require `Normalized` inputs,
    since `∀ prv, c.Assumptions prv` is unprovable). Instead, `PublicAssumptions` may
    constrain only `pub`, `ProverAssumptions` states the honest-prover precondition on
    `prv`, and `main` enforces `assertBool prv` in-circuit so `soundness` proves `IsBool prv`. -/
def privateXorTop (p : ℕ) [Fact p.Prime] : TopLevelCircuit (F p) field field field where
  main := fun (pub, prv) => do
    assertBool prv
    let out <== pub + prv - 2 * pub * prv
    return out
  PublicAssumptions := fun pub => IsBool pub
  ProverAssumptions := fun _ prv => IsBool prv
  Spec := fun pub prv out => IsBool prv ∧ out = pub + prv - 2 * pub * prv
  soundness := by
    circuit_proof_start
    subst h_input
    refine ⟨h_holds.1, ?_⟩
    dsimp only [ExplicitCircuit.output, Expression.eval]
    exact h_holds.2
  completeness := by
    circuit_proof_start
    subst h_input
    exact ⟨h_assumptions.2, h_env⟩

/-- Verified `FormalCircuit` over `ProvablePair (fields 1) (fields 1)` for testing
    `TopLevelCircuit.ofSplit` and `TopLevelCircuit.ofPrivate`. -/
def mulAddFormalPair (p : ℕ) [Fact p.Prime] :
    FormalCircuit (F p) (ProvablePair (fields 1) (fields 1)) field where
  main := fun (a, b) => do
    let w <== a[0] * b[0] + 5
    return w
  Spec := fun (a, b) out => out = a[0] * b[0] + 5
  soundness := by
    circuit_proof_start
    subst h_input
    simp_all
  completeness := by
    circuit_proof_start
    simp_all

/-- Verified `FormalAssertion` over `ProvablePair (fields 2) field`: asserts `a * b = c`
    with public `(a, c)` and private `b`. -/
def mulAssertSplit (p : ℕ) [Fact p.Prime] :
    FormalAssertion (F p) (ProvablePair (fields 2) field) where
  main := fun (pub, b) => do
    assertZero (pub[0] * b - pub[1])
  Spec := fun (pub, b) => pub[0] * b = pub[1]
  soundness := by
    circuit_proof_start
    subst h_input
    rw [sub_eq_zero] at h_holds
    simp_all
  completeness := by
    circuit_proof_start
    subst h_input
    rw [sub_eq_zero]
    simp_all

/-- Edge-case `FormalCircuit` whose outputs include a pass-through input, a
    compound expression, and a duplicate witness variable. -/
def nonVarOutputFormal (p : ℕ) [Fact p.Prime] : FormalCircuit (F p) field (fields 4) where
  main := fun x => do
    let w <== x * x
    return #v[x, x + 1, w, w]
  Spec := fun x out => out = #v[x, x + 1, x * x, x * x]
  soundness := by
    circuit_proof_start
    simp_all
  completeness := by
    circuit_proof_start
    simp_all

/-- Edge-case `FormalCircuit` returning a constant output `#v[42]`. -/
def constOutputFormal (p : ℕ) [Fact p.Prime] : FormalCircuit (F p) field (fields 1) where
  main := fun _ => do
    return #v[(42 : Expression (F p))]
  Spec := fun _ out => out = #v[42]
  soundness := by
    circuit_proof_start
  completeness := by
    circuit_proof_start

/-- Edge-case `FormalCircuit` returning a quadratic compound output `#v[x * x]`. -/
def quadOutputFormal (p : ℕ) [Fact p.Prime] : FormalCircuit (F p) field (fields 1) where
  main := fun x => do
    return #v[x * x]
  Spec := fun x out => out = #v[x * x]
  soundness := by
    circuit_proof_start
  completeness := by
    circuit_proof_start

-- Compile-time check that all `TopLevelCircuit.of*` constructors typecheck as expected.
#check (TopLevelCircuit.ofPublic (nonVarOutputFormal p1009))
#check (TopLevelCircuit.ofPrivate (mulAddFormalPair p1009))
#check (TopLevelCircuit.ofSplit (mulAddFormalPair p1009))
#check (TopLevelCircuit.ofGeneralPublic (Circomlib.Num2Bits.arbitraryBitLengthCircuit (p := p1009) 8))
#check (TopLevelCircuit.ofGeneralPrivate (Circomlib.Num2Bits.arbitraryBitLengthCircuit (p := p1009) 8))
#check (TopLevelCircuit.ofAssertionPublic (mulAssertSplit p1009))
#check (TopLevelCircuit.ofAssertionPrivate (mulAssertSplit p1009))
#check (TopLevelCircuit.ofAssertionSplit (mulAssertSplit p1009))

/- End-to-end Groth16 prove/verify on BN254 using `mulAddTop.compile`:
   confirms `public.json` contains ONLY `[output, pubInput]` and excludes the
   private input. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "groth16_prv" fun dir => do
    let compiled ← match (mulAddTop Specs.Poseidon.BN254_PRIME).compile { inputNames := ["pub", "priv"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL groth16 mulAddTop.compile: {e}"
    if compiled.constraints.nOutputs ≠ 1 || compiled.constraints.nPubInputs ≠ 1 || compiled.constraints.nPrvInputs ≠ 1 then
      throw <| IO.userError s!"FAIL groth16 compiled.constraints header mismatch"
    let wasmPath := s!"{dir}/circuit.wasm"
    let r1csPath := s!"{dir}/circuit.r1cs"
    let inPath := s!"{dir}/input.json"
    let wtnsPath := s!"{dir}/witness.wtns"
    let pot0 := s!"{dir}/pot6_0000.ptau"
    let pot1 := s!"{dir}/pot6_0001.ptau"
    let potFinal := s!"{dir}/pot6_final.ptau"
    let zkey0Path := s!"{dir}/circuit_0.zkey"
    let zkeyPath := s!"{dir}/circuit.zkey"
    let vkeyPath := s!"{dir}/vkey.json"
    let proofPath := s!"{dir}/proof.json"
    let pubPath := s!"{dir}/public.json"
    IO.FS.writeBinFile wasmPath compiled.wasm
    IO.FS.writeBinFile r1csPath compiled.r1csBin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL groth16 wasm-validate: {v.stderr}"
    let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
    if info.exitCode ≠ 0 then throw <| IO.userError s!"FAIL groth16 r1cs info: {info.stderr}"
    if !hasSubstr info.stdout "# of Public Inputs: 1" || !hasSubstr info.stdout "# of Private Inputs: 1" then
      throw <| IO.userError s!"FAIL groth16 r1cs info mismatch: {info.stdout}"
    IO.FS.writeFile inPath "{\"pub\": \"3\", \"priv\": \"4\"}"
    let runSnark (label : String) (args : Array String) : IO String := do
      let r ← IO.Process.output { cmd := "snarkjs", args }
      if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL groth16 {label}: {r.stderr}\n{r.stdout}"
      pure r.stdout
    let _ ← runSnark "wtns calculate" #["wtns", "calculate", wasmPath, inPath, wtnsPath]
    let _ ← runSnark "wtns check" #["wtns", "check", r1csPath, wtnsPath]
    let _ ← runSnark "pot new" #["powersoftau", "new", "bn128", "6", pot0]
    let _ ← runSnark "pot contribute" #["powersoftau", "contribute", pot0, pot1, "--name=test", "-e=clean_test"]
    let _ ← runSnark "pot prepare" #["powersoftau", "prepare", "phase2", pot1, potFinal]
    let _ ← runSnark "groth16 setup" #["groth16", "setup", r1csPath, potFinal, zkey0Path]
    let _ ← runSnark "zkey contribute" #["zkey", "contribute", zkey0Path, zkeyPath, "-e=clean-ci-test"]
    let _ ← runSnark "export vkey" #["zkey", "export", "verificationkey", zkeyPath, vkeyPath]
    let _ ← runSnark "groth16 prove" #["groth16", "prove", zkeyPath, wtnsPath, proofPath, pubPath]
    let verifyOut ← runSnark "groth16 verify" #["groth16", "verify", vkeyPath, pubPath, proofPath]
    if !hasSubstr verifyOut "OK!" then throw <| IO.userError s!"FAIL groth16 verify: {verifyOut}"
    let pubJson ← IO.FS.readFile pubPath
    let parsed ← match Lean.Json.parse pubJson with
      | .ok j => pure j | .error e => throw <| IO.userError s!"FAIL parse public.json: {e}"
    let expectedPub := Lean.Json.arr #[Lean.Json.str "17", Lean.Json.str "3"]
    if parsed != expectedPub then
      throw <| IO.userError s!"FAIL groth16 public.json: got {pubJson}, expected [\"17\", \"3\"] (private input must be excluded)"
    IO.println "OK: Groth16 prove/verify with private input via TopLevelCircuit.compile (public.json = [output, pubInput])"

/- Constrained private-input boolean XOR `TopLevelCircuit`: accepts boolean private
   inputs `(1, 1) -> 0`, `(1, 0) -> 1`, and rejects non-boolean private input `(1, 2)`
   in `snarkjs wtns check`. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "prv_xor" fun dir => do
    let compiled ← match (privateXorTop Specs.Poseidon.BN254_PRIME).compile { inputNames := ["pub", "priv"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL privateXorTop.compile: {e}"
    let wasmPath := s!"{dir}/xor.wasm"
    let r1csPath := s!"{dir}/xor.r1cs"
    let wtnsPath := s!"{dir}/xor.wtns"
    IO.FS.writeBinFile wasmPath compiled.wasm
    IO.FS.writeBinFile r1csPath compiled.r1csBin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL privateXorTop validate: {v.stderr}"
    for (pub, prv, exp) in [(1, 1, 0), (1, 0, 1), (0, 1, 1), (0, 0, 0)] do
      let wit ← witnessFor wasmPath (String.intercalate "" ["{\"pub\": \"", toString pub, "\", \"priv\": \"", toString prv, "\"}"]) (some wtnsPath)
      if wit.getD 1 99 ≠ exp then throw <| IO.userError s!"FAIL privateXorTop({pub}, {prv}) = {wit.getD 1 99}, expected {exp}"
      let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
      if chk.exitCode ≠ 0 then throw <| IO.userError s!"FAIL privateXorTop wtns check ({pub}, {prv}): {chk.stderr}"
    -- Non-boolean private input (prv = 2) must fail R1CS `assertBool` constraint.
    let _ ← witnessFor wasmPath "{\"pub\": \"1\", \"priv\": \"2\"}" (some wtnsPath)
    let badChk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
    if badChk.exitCode = 0 then
      throw <| IO.userError "FAIL privateXorTop unexpectedly accepted non-boolean private input prv=2"
    IO.println "OK: privateXorTop enforces in-circuit assertBool on private input (accepts booleans, rejects prv=2)"

/- `TopLevelCircuit` compilation on BN254 Poseidon1 (`ofPublic`) & Poseidon2
   (`poseidon2PrivateTop` with 1 public + 1 private input). -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "typed_poseidon" fun dir => do
    -- Poseidon1 (1 public input via `TopLevelCircuit.ofPublic`)
    let p1Top := TopLevelCircuit.ofPublic (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2)
    let p1 ← match p1Top.compile { inputNames := ["in"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL typed Poseidon1: {e}"
    let w1 := s!"{dir}/poseidon1.wasm"
    let r1 := s!"{dir}/poseidon1.r1cs"
    let wtns1 := s!"{dir}/poseidon1.wtns"
    IO.FS.writeBinFile w1 p1.wasm
    IO.FS.writeBinFile r1 p1.r1csBin
    let v1 ← IO.Process.output { cmd := "wasm-validate", args := #[w1] }
    if v1.exitCode ≠ 0 then throw <| IO.userError s!"FAIL typed Poseidon1 validate: {v1.stderr}"
    let wit1 ← witnessFor w1 "{\"in\": \"0\"}" (some wtns1)
    if wit1.getD 1 0 ≠ 19014214495641488759237505126948346942972912379615652741039992445865937985820 then
      throw <| IO.userError s!"FAIL typed Poseidon1 output mismatch: {wit1.getD 1 0}"
    let chk1 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1, wtns1] }
    if chk1.exitCode ≠ 0 then throw <| IO.userError s!"FAIL typed Poseidon1 wtns check: {chk1.stderr}"
    -- Poseidon2 with 1 public + 1 private input (`poseidon2PrivateTop`)
    let p2 ← match poseidon2PrivateTop.compile { inputNames := ["pub", "priv"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL typed Poseidon2: {e}"
    let w2 := s!"{dir}/poseidon2.wasm"
    let r2 := s!"{dir}/poseidon2.r1cs"
    let wtns2 := s!"{dir}/poseidon2.wtns"
    IO.FS.writeBinFile w2 p2.wasm
    IO.FS.writeBinFile r2 p2.r1csBin
    let info2 ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r2] }
    if info2.exitCode ≠ 0 then throw <| IO.userError s!"FAIL typed Poseidon2 r1cs info: {info2.stderr}"
    if !hasSubstr info2.stdout "# of Outputs: 1" || !hasSubstr info2.stdout "# of Public Inputs: 1" || !hasSubstr info2.stdout "# of Private Inputs: 1" then
      throw <| IO.userError s!"FAIL typed Poseidon2 r1cs info mismatch: {info2.stdout}"
    let wit2 ← witnessFor w2 "{\"pub\": \"1\", \"priv\": \"2\"}" (some wtns2)
    let chk2 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r2, wtns2] }
    if chk2.exitCode ≠ 0 then throw <| IO.userError s!"FAIL typed Poseidon2 wtns check: {chk2.stderr}"
    let expected2 := ZMod.val (Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.params_t3 #v[1, 2])
    if wit2.getD 1 0 ≠ expected2 then
      throw <| IO.userError s!"FAIL typed Poseidon2 output mismatch: got {wit2.getD 1 0}, expected {expected2}"
    IO.println "OK: TopLevelCircuit compiles Poseidon1 (ofPublic) & Poseidon2 (private input) + wtns check"

/- `TopLevelCircuit` compilation on 255-bit BLS12-381 scalar field (`defaultNumWords = 4`),
   verified end-to-end with `wasm-validate`, `snarkjs r1cs info`, `wtns calculate`, and `wtns check`. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "bls_top" fun dir => do
    let p := BLS12_381.scalarFieldSize
    if defaultNumWords p ≠ 4 then
      throw <| IO.userError s!"FAIL BLS12-381 defaultNumWords = {defaultNumWords p}, expected 4"
    let compiled ← match (mulAddTop p).compile { inputNames := ["pub", "priv"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL BLS12-381 mulAddTop.compile: {e}"
    let wasmPath := s!"{dir}/bls12381.wasm"
    let r1csPath := s!"{dir}/bls12381.r1cs"
    let wtnsPath := s!"{dir}/bls12381.wtns"
    IO.FS.writeBinFile wasmPath compiled.wasm
    IO.FS.writeBinFile r1csPath compiled.r1csBin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL BLS12-381 wasm-validate: {v.stderr}"
    let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
    if info.exitCode ≠ 0 then throw <| IO.userError s!"FAIL BLS12-381 r1cs info: {info.stderr}"
    if !hasSubstr info.stdout "bls12-381" || !hasSubstr info.stdout "# of Private Inputs: 1" then
      throw <| IO.userError s!"FAIL BLS12-381 r1cs info mismatch: {info.stdout}"
    -- Boundary 255-bit values: pub = p - 2, priv = p - 3 => pub * priv + 5 ≡ (-2)*(-3) + 5 = 11 (mod p)
    let a := p - 2
    let b := p - 3
    let wit ← witnessFor wasmPath (String.intercalate "" ["{\"pub\": \"", toString a, "\", \"priv\": \"", toString b, "\"}"]) (some wtnsPath)
    if wit.getD 1 0 ≠ 11 then
      throw <| IO.userError s!"FAIL BLS12-381 output: got {wit.getD 1 0}, expected 11"
    if wit.getD 2 0 ≠ a || wit.getD 3 0 ≠ b then
      throw <| IO.userError s!"FAIL BLS12-381 inputs mismatch"
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
    if chk.exitCode ≠ 0 then throw <| IO.userError s!"FAIL BLS12-381 wtns check: {chk.stderr}"
    IO.println "OK: BLS12-381 (255-bit, numWords=4) TopLevelCircuit + snarkjs wtns check"

/- 35-bit `pSHA256` (internal `numWords = 2`, external `abiNumWords = 1`, `n8 = 8`)
   and custom `numWords = 5` on BN254 (via low-level API, internal 5 limbs, external `n8 = 32`):
   verifies decoupled `abiN32` keeps `.wtns` and `.r1cs` `n8` in sync for constraint checks. -/
#eval! withTools ["wasm-validate", "snarkjs", "node"] do
  withTempDir "abi_n32" fun dir => do
    -- 1. pSHA256 (35-bit prime): defaultNumWords = 2, abiNumWords = 1 (n8 = 8)
    let shaCompiled ← match (mulAddTop pSHA256).compile { inputNames := ["pub", "priv"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL pSHA256 mulAddTop.compile: {e}"
    let shaWasm := s!"{dir}/psha256_muladd.wasm"
    let shaR1cs := s!"{dir}/psha256_muladd.r1cs"
    let shaWtns := s!"{dir}/psha256_muladd.wtns"
    IO.FS.writeBinFile shaWasm shaCompiled.wasm
    IO.FS.writeBinFile shaR1cs shaCompiled.r1csBin
    let vSha ← IO.Process.output { cmd := "wasm-validate", args := #[shaWasm] }
    if vSha.exitCode ≠ 0 then throw <| IO.userError s!"FAIL pSHA256 wasm-validate: {vSha.stderr}"
    let infoSha ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", shaR1cs] }
    if infoSha.exitCode ≠ 0 then throw <| IO.userError s!"FAIL pSHA256 r1cs info: {infoSha.stderr}"
    let aSha := 2^33 + 7
    let bSha := pSHA256 - 3
    let expectedSha := (aSha * bSha + 5) % pSHA256
    let witSha ← witnessFor shaWasm
      (String.intercalate "" ["{\"pub\": \"", toString aSha, "\", \"priv\": \"", toString bSha, "\"}"])
      (some shaWtns)
    if witSha.getD 1 0 ≠ expectedSha then
      throw <| IO.userError s!"FAIL pSHA256 output: got {witSha.getD 1 0}, expected {expectedSha}"
    checkBinR1csWtns shaR1cs shaWtns 8
    -- Verify lazy JSON serialization and direct `toR1CSJson` agree
    let shaJson := shaCompiled.toR1CSJson
    let shaJsonDirect ← match (mulAddTop pSHA256).toR1CSJson { inputNames := ["pub", "priv"] } with
      | .ok s => pure s | .error e => throw <| IO.userError s!"FAIL pSHA256 toR1CSJson: {e}"
    if shaJson ≠ shaJsonDirect || !hasSubstr shaJson "\"nPrvInputs\": 1" then
      throw <| IO.userError "FAIL pSHA256 toR1CSJson mismatch or missing nPrvInputs"
    -- 2. Custom `numWords = 5` on BN254 via low-level API (internal 5 limbs, external n8 = 32)
    let bnP := Specs.Poseidon.BN254_PRIME
    let bnOps : List (Operation Specs.Poseidon.F) :=
      [.witness 1 (.ir [] (.lit #v[.add (.mul (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))) (.const 5)])),
       .assert (.add (.var ⟨2⟩) (.mul (.const (-1)) (.add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.const 5))))]
    let bn5WasmBytes ← match compileModule bnP 2 ["pub", "priv"] [2] bnOps 5 (numPrvInputs := 1) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL BN254 nw=5 compileModule: {e}"
    let bn5R1csBytes ← match compileR1CSBin bnP 2 ["pub", "priv"] [2] bnOps 5 (numPrvInputs := 1) with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL BN254 nw=5 compileR1CSBin: {e}"
    let bn5Wasm := s!"{dir}/bn254_nw5.wasm"
    let bn5R1cs := s!"{dir}/bn254_nw5.r1cs"
    let bn5Wtns := s!"{dir}/bn254_nw5.wtns"
    IO.FS.writeBinFile bn5Wasm bn5WasmBytes
    IO.FS.writeBinFile bn5R1cs bn5R1csBytes
    let vBn5 ← IO.Process.output { cmd := "wasm-validate", args := #[bn5Wasm] }
    if vBn5.exitCode ≠ 0 then throw <| IO.userError s!"FAIL BN254 nw=5 wasm-validate: {vBn5.stderr}"
    let aBn := bnP - 2
    let bBn := bnP - 5
    let witBn5 ← witnessFor bn5Wasm
      (String.intercalate "" ["{\"pub\": \"", toString aBn, "\", \"priv\": \"", toString bBn, "\"}"])
      (some bn5Wtns)
    -- (-2)*(-5) + 5 = 15 (mod bnP)
    if witBn5.getD 1 0 ≠ 15 then
      throw <| IO.userError s!"FAIL BN254 nw=5 output: got {witBn5.getD 1 0}, expected 15"
    let chkBn5 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", bn5R1cs, bn5Wtns] }
    if chkBn5.exitCode ≠ 0 then throw <| IO.userError s!"FAIL BN254 nw=5 wtns check: {chkBn5.stderr}\n{chkBn5.stdout}"
    IO.println "OK: pSHA256 (35-bit, nw=2, n8=8) and BN254 (custom nw=5, n8=32) match headers and pass constraint checks"

/- Constant output (`#v[42]`), quadratic compound output (`#v[x * x]`), and
   all-private inputs (`nPubInputs = 0`, `nPrvInputs = 2` via `TopLevelCircuit.ofPrivate`). -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "edge_outputs" fun dir => do
    -- 1. Constant output `#v[42]`
    let co ← match (TopLevelCircuit.ofPublic (constOutputFormal Specs.Poseidon.BN254_PRIME)).compile { inputNames := ["x"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL constOutput: {e}"
    let coWasm := s!"{dir}/const_out.wasm"
    let coR1cs := s!"{dir}/const_out.r1cs"
    let coWtns := s!"{dir}/const_out.wtns"
    IO.FS.writeBinFile coWasm co.wasm
    IO.FS.writeBinFile coR1cs co.r1csBin
    let vCo ← IO.Process.output { cmd := "wasm-validate", args := #[coWasm] }
    if vCo.exitCode ≠ 0 then throw <| IO.userError s!"FAIL constOutput validate: {vCo.stderr}"
    let witCo ← witnessFor coWasm "{\"x\": \"9\"}" (some coWtns)
    -- Signal 0 = 1, signal 1 = output 42, signal 2 = input x = 9
    if witCo ≠ [1, 42, 9] then throw <| IO.userError s!"FAIL constOutput witness: {witCo}"
    let chkCo ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", coR1cs, coWtns] }
    if chkCo.exitCode ≠ 0 then throw <| IO.userError s!"FAIL constOutput wtns check: {chkCo.stderr}\n{chkCo.stdout}"
    -- 2. Quadratic compound output `#v[x * x]`
    let qo ← match (TopLevelCircuit.ofPublic (quadOutputFormal Specs.Poseidon.BN254_PRIME)).compile { inputNames := ["x"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL quadOutput: {e}"
    let qoWasm := s!"{dir}/quad_out.wasm"
    let qoR1cs := s!"{dir}/quad_out.r1cs"
    let qoWtns := s!"{dir}/quad_out.wtns"
    IO.FS.writeBinFile qoWasm qo.wasm
    IO.FS.writeBinFile qoR1cs qo.r1csBin
    let vQo ← IO.Process.output { cmd := "wasm-validate", args := #[qoWasm] }
    if vQo.exitCode ≠ 0 then throw <| IO.userError s!"FAIL quadOutput validate: {vQo.stderr}"
    let witQo ← witnessFor qoWasm "{\"x\": \"13\"}" (some qoWtns)
    if witQo.getD 1 0 ≠ 169 then throw <| IO.userError s!"FAIL quadOutput witness: {witQo}"
    let chkQo ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", qoR1cs, qoWtns] }
    if chkQo.exitCode ≠ 0 then throw <| IO.userError s!"FAIL quadOutput wtns check: {chkQo.stderr}\n{chkQo.stdout}"
    -- 3. All-private inputs (`nPubInputs = 0`, `nPrvInputs = 2`) via `TopLevelCircuit.ofPrivate`
    let ap ← match (TopLevelCircuit.ofPrivate (mulAddFormalPair Specs.Poseidon.BN254_PRIME)).compile
        { inputNames := ["a", "b"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL allPrivate: {e}"
    let apWasm := s!"{dir}/all_private.wasm"
    let apR1cs := s!"{dir}/all_private.r1cs"
    let apWtns := s!"{dir}/all_private.wtns"
    IO.FS.writeBinFile apWasm ap.wasm
    IO.FS.writeBinFile apR1cs ap.r1csBin
    let infoAp ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", apR1cs] }
    if infoAp.exitCode ≠ 0 then throw <| IO.userError s!"FAIL allPrivate info: {infoAp.stderr}"
    if !hasSubstr infoAp.stdout "# of Outputs: 1" || !hasSubstr infoAp.stdout "# of Public Inputs: 0" || !hasSubstr infoAp.stdout "# of Private Inputs: 2" then
      throw <| IO.userError s!"FAIL allPrivate info mismatch: {infoAp.stdout}"
    let witAp ← witnessFor apWasm "{\"a\": \"6\", \"b\": \"7\"}" (some apWtns)
    if witAp.take 4 ≠ [1, 47, 6, 7] then throw <| IO.userError s!"FAIL allPrivate witness: {witAp}"
    let chkAp ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", apR1cs, apWtns] }
    if chkAp.exitCode ≠ 0 then throw <| IO.userError s!"FAIL allPrivate wtns check: {chkAp.stderr}\n{chkAp.stdout}"
    -- 4. Split wrapper (`TopLevelCircuit.ofSplit`)
    let sp ← match (TopLevelCircuit.ofSplit (mulAddFormalPair Specs.Poseidon.BN254_PRIME)).toR1CS
        { inputNames := ["pub", "priv"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL ofSplit.toR1CS: {e}"
    if sp.nOutputs ≠ 1 || sp.nPubInputs ≠ 1 || sp.nPrvInputs ≠ 1 then
      throw <| IO.userError s!"FAIL ofSplit.toR1CS header mismatch"
    IO.println "OK: constant output, quadratic output, all-private (ofPrivate), and ofSplit pass wtns check"

/- `TopLevelCircuit.ofGeneralPublic`, `ofGeneralPrivate`, `ofAssertionSplit`, and
   materialized non-witness outputs on small prime `p1009` (`defaultNumWords = 1`). -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "typed_wrappers" fun dir => do
    if defaultNumWords p1009 ≠ 1 then
      throw <| IO.userError s!"FAIL p1009 defaultNumWords = {defaultNumWords p1009}, expected 1"
    -- GeneralFormalCircuit: Num2Bits 8 (both public and private)
    let nb ← match (TopLevelCircuit.ofGeneralPublic (Circomlib.Num2Bits.arbitraryBitLengthCircuit (p := p1009) 8)).compile
        { inputNames := ["x"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL typed Num2Bits: {e}"
    let nbPrv ← match (TopLevelCircuit.ofGeneralPrivate (Circomlib.Num2Bits.arbitraryBitLengthCircuit (p := p1009) 8)).toR1CS
        { inputNames := ["x"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL typed Num2Bits private: {e}"
    if nbPrv.nPubInputs ≠ 0 || nbPrv.nPrvInputs ≠ 1 || nbPrv.nOutputs ≠ 8 then
      throw <| IO.userError "FAIL ofGeneralPrivate Num2Bits header mismatch"
    let nbWasm := s!"{dir}/num2bits.wasm"
    let nbR1cs := s!"{dir}/num2bits.r1cs"
    IO.FS.writeBinFile nbWasm nb.wasm
    IO.FS.writeBinFile nbR1cs nb.r1csBin
    let v1 ← IO.Process.output { cmd := "wasm-validate", args := #[nbWasm] }
    if v1.exitCode ≠ 0 then throw <| IO.userError s!"FAIL typed Num2Bits validate: {v1.stderr}"
    let witNb ← witnessFor nbWasm "{\"x\": \"42\"}"
    -- Outputs-first: signal 0 = 1, signals 1..8 = bits of 42 (0,1,0,1,0,1,0,0), signal 9 = 42
    if witNb.take 10 ≠ [1, 0, 1, 0, 1, 0, 1, 0, 0, 42] then
      throw <| IO.userError s!"FAIL typed Num2Bits witness: {witNb}"
    -- FormalAssertion via `ofAssertionSplit`: public `(a, c)`, private `b`, asserts `a * b = c`
    let fa ← match (TopLevelCircuit.ofAssertionSplit (mulAssertSplit p1009)).compile
        { inputNames := ["a", "c", "b"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL typed FormalAssertion: {e}"
    let faWasm := s!"{dir}/assert.wasm"
    let faR1cs := s!"{dir}/assert.r1cs"
    IO.FS.writeBinFile faWasm fa.wasm
    IO.FS.writeBinFile faR1cs fa.r1csBin
    let infoFa ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", faR1cs] }
    if infoFa.exitCode ≠ 0 then throw <| IO.userError s!"FAIL typed FormalAssertion info: {infoFa.stderr}"
    if !hasSubstr infoFa.stdout "# of Outputs: 0" || !hasSubstr infoFa.stdout "# of Public Inputs: 2" || !hasSubstr infoFa.stdout "# of Private Inputs: 1" then
      throw <| IO.userError s!"FAIL typed FormalAssertion info mismatch: {infoFa.stdout}"
    let witFa ← witnessFor faWasm "{\"a\": \"3\", \"c\": \"21\", \"b\": \"7\"}"
    -- Layout: [1, a=3, c=21, b=7] (product `a * b` is absorbed with no intermediate)
    if witFa ≠ [1, 3, 21, 7] then
      throw <| IO.userError s!"FAIL typed FormalAssertion witness: {witFa}"
    -- Non-witness-var outputs: returns #v[x, x + 1, w, w]
    let nvo ← match (TopLevelCircuit.ofPublic (nonVarOutputFormal p1009)).compile { inputNames := ["x"] } with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL nonVarOutput: {e}"
    let nvoWasm := s!"{dir}/nonvar_out.wasm"
    let nvoR1cs := s!"{dir}/nonvar_out.r1cs"
    IO.FS.writeBinFile nvoWasm nvo.wasm
    IO.FS.writeBinFile nvoR1cs nvo.r1csBin
    let v3 ← IO.Process.output { cmd := "wasm-validate", args := #[nvoWasm] }
    if v3.exitCode ≠ 0 then throw <| IO.userError s!"FAIL nonVarOutput validate: {v3.stderr}"
    let info3 ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", nvoR1cs] }
    if !hasSubstr info3.stdout "# of Outputs: 4" then
      throw <| IO.userError s!"FAIL nonVarOutput info: {info3.stdout}"
    let witNvo ← witnessFor nvoWasm "{\"x\": \"6\"}"
    -- Signals 1..4 = [6, 7, 36, 36], signal 5 = input 6
    if witNvo.take 6 ≠ [1, 6, 7, 36, 36, 6] then
      throw <| IO.userError s!"FAIL nonVarOutput witness: {witNvo}"
    IO.println "OK: TopLevelCircuit.ofGeneral*, ofAssertionSplit, and materialized non-var outputs"

/-! ## Large-circuit scale tests -/

/- Large multi-word BN254 circuit with 16,000 4-limb witnesses (64,000 limbs),
   plus let-steps and R1CS assertions. Verified with `wasm-validate`,
   `snarkjs wtns calculate`, and `snarkjs wtns check`. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "scale_16k" fun dir => do
    let p := Specs.Poseidon.BN254_PRIME
    let n := 16000
    -- Chain: w_0 = x + 1; w_{i+1} = w_i + 1 (using a letF step on every 100th op
    -- and an assert on every 100th op so steps, chunking, and R1CS all run at scale).
    let ops : List (Operation Specs.Poseidon.F) :=
      (List.range n).foldl (fun acc i =>
        let prev := Expression.var (F := Specs.Poseidon.F) ⟨i⟩
        let wOp : Operation Specs.Poseidon.F :=
          if i % 100 = 0 then
            .witness 1 (.ir [.letF (.add (.expr prev) (.const 1))] (.lit #v[.localVar 0]))
          else
            .witness 1 (.ir [] (.lit #v[.add (.expr prev) (.const 1)]))
        if i % 100 = 0 then
          let aOp : Operation Specs.Poseidon.F :=
            .assert (.add (.var ⟨i + 1⟩) (.mul (.const (-1)) (.add prev (.const 1))))
          aOp :: wOp :: acc
        else
          wOp :: acc
      ) [] |>.reverse
    let t0 ← IO.monoMsNow
    let wasm ← match compileModule p 1 ["x"] [n] ops 4 with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL 16K BN254 compileModule: {e}"
    let t1 ← IO.monoMsNow
    let r1cs ← match compileR1CSBin p 1 ["x"] [n] ops 4 with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL 16K BN254 compileR1CSBin: {e}"
    let t2 ← IO.monoMsNow
    let wasmPath := s!"{dir}/scale_16k_bn254.wasm"
    let r1csPath := s!"{dir}/scale_16k_bn254.r1cs"
    let wtnsPath := s!"{dir}/scale_16k_bn254.wtns"
    IO.FS.writeBinFile wasmPath wasm
    IO.FS.writeBinFile r1csPath r1cs
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL 16K BN254 wasm-validate: {v.stderr}"
    let wit ← witnessFor wasmPath "{\"x\": \"42\"}" (some wtnsPath)
    if wit.length ≠ n + 2 then
      throw <| IO.userError s!"FAIL 16K BN254 witness len: {wit.length}, expected {n + 2}"
    if wit.getD 1 0 ≠ 42 + n then
      throw <| IO.userError s!"FAIL 16K BN254 output: got {wit.getD 1 0}, expected {42 + n}"
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
    if chk.exitCode ≠ 0 then throw <| IO.userError s!"FAIL 16K BN254 wtns check: {chk.stderr}"
    IO.println s!"OK: 16,000 4-limb BN254 witnesses (64K limbs) compile ({t1 - t0} ms WASM, {t2 - t1} ms R1CS, {wasm.size} bytes) + wasm-validate + snarkjs wtns check"

/- Many named inputs (> 1,000 inputs): verifies flat dispatch stays well within
   V8's parameter and control-depth limits. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "scale_1050" fun dir => do
    let nInputs := 1050
    let names := (List.range nInputs).map fun i => s!"x{i}"
    -- Output = x0 + x1049
    let ops : List (Operation (F p1009)) :=
      [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.expr (.var ⟨nInputs - 1⟩))]))]
    let wasm ← match compileModule p1009 nInputs names [nInputs] ops 1 with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL 1050 inputs: {e}"
    let wasmPath := s!"{dir}/scale_1050_inputs.wasm"
    IO.FS.writeBinFile wasmPath wasm
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL 1050 inputs validate: {v.stderr}"
    let inputObj := Lean.Json.mkObj ((List.range nInputs).map fun i =>
      (s!"x{i}", Lean.Json.str (if i = 0 then "13" else if i = nInputs - 1 then "29" else "0")))
    let wit ← witnessFor wasmPath inputObj.compress
    if wit.getD 1 0 ≠ 42 then
      throw <| IO.userError s!"FAIL 1050 inputs output: got {wit.getD 1 0}, expected 42"
    IO.println s!"OK: 1,050 named inputs validate and compute under V8/snarkjs"

/- Real `SHA256.CompressBlock.circuit` over `pSHA256` (35-bit prime, `numWords = 2`,
   768 input bits + ~32K two-limb witnesses = 80,705 signals).
   Compiled with all-public inputs via `TopLevelCircuit.ofPublic` so the gadget's
   `Normalized` input assumptions live in `PublicAssumptions` (soundness holds
   without assuming anything on private inputs). Validated with `wasm-validate`,
   executed by `snarkjs wtns calculate`, checked against `Specs.SHA256.compressBlock`,
   and checked against every binary `.r1cs` constraint. -/
#eval! withTools ["wasm-validate", "snarkjs", "node"] do
  withTempDir "scale_sha256" fun dir => do
    let t0 ← IO.monoMsNow
    let shaTop := TopLevelCircuit.ofPublic (Gadgets.SHA256.CompressBlock.circuit (p := pSHA256))
    let compiled ← match shaTop.compile with
      | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL SHA256Compress compile: {e}"
    let t1 ← IO.monoMsNow
    let wasmPath := s!"{dir}/sha256_compress.wasm"
    let r1csPath := s!"{dir}/sha256_compress.r1cs"
    let wtnsPath := s!"{dir}/sha256_compress.wtns"
    IO.FS.writeBinFile wasmPath compiled.wasm
    IO.FS.writeBinFile r1csPath compiled.r1csBin
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wasmPath] }
    if v.exitCode ≠ 0 then throw <| IO.userError s!"FAIL SHA256Compress wasm-validate: {v.stderr}"
    let info ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", r1csPath] }
    if info.exitCode ≠ 0 then throw <| IO.userError s!"FAIL SHA256Compress r1cs info: {info.stderr}"
    -- Encode initial SHA-256 state `Specs.SHA256.H0` (8 x 32-bit words, LSB-first per word)
    -- and a 16-word all-zero block (768 public input bits total).
    let stateBits : List ℕ := Specs.SHA256.H0.toList >>= fun w =>
      (List.range 32).map fun b => (w >>> b) % 2
    let blockBits : List ℕ := List.replicate 512 0
    let allInputs : List ℕ := stateBits ++ blockBits
    let inJson := Lean.Json.mkObj [("in", Lean.Json.arr (allInputs.map (fun b => Lean.Json.str (toString b)) |>.toArray))]
    let wit ← witnessFor wasmPath inJson.compress (some wtnsPath)
    -- Outputs-first: signals 1..256 are the 8 output 32-bit words (LSB-first).
    let expectedState := Specs.SHA256.compressBlock Specs.SHA256.H0 (Vector.replicate 16 0)
    let expectedBits : List ℕ := expectedState.toList >>= fun w =>
      (List.range 32).map fun b => (w >>> b) % 2
    let actualBits := (wit.drop 1).take 256
    if actualBits ≠ expectedBits then
      throw <| IO.userError "FAIL SHA256Compress output mismatch vs Specs.SHA256.compressBlock"
    checkBinR1csWtns r1csPath wtnsPath 8
    IO.println s!"OK: SHA256.CompressBlock ({wit.length} signals, {compiled.wasm.size} bytes WASM, {compiled.r1csBin.size} bytes R1CS, {t1 - t0} ms) validates, matches spec, and passes all R1CS constraints (n8=8)"

end TestWasmCompile
