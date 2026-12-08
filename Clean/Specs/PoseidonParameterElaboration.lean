/-
Term elaborator that runs the executable Poseidon parameter generator once and
emits ordinary typed vector syntax. This avoids runtime regeneration while
keeping the large numeric tables out of the checked-in source.
-/
module

public import Clean.Specs.PoseidonParameterGeneration

public meta import Lean.Elab.Term
public meta import Clean.Specs.PoseidonParameterGeneration

@[expose] public section

namespace Specs.Poseidon.ParameterGeneration

open Lean Elab Term

meta def vectorSyntax (values : Array ℕ) : TermElabM (TSyntax `term) := do
  let entries : Array (TSyntax `term) := values.map quote
  `(#v[$entries,*])

meta def matrixSyntax (matrix : Matrix) : TermElabM (TSyntax `term) := do
  let rows ← matrix.mapM vectorSyntax
  `(#v[$rows,*])

meta def elabPoseidonParameters (cfg : FieldConfig) (width nPartial : ℕ)
    (expectedType : Option Expr) : TermElabM Expr := do
  let generated := reproduceWith cfg width nPartial
  let c ← vectorSyntax generated.C
  let m ← matrixSyntax generated.M
  let p ← matrixSyntax generated.P
  let s ← vectorSyntax generated.S
  let term ← `({ C := $c, M := $m, P := $p, S := $s })
  elabTerm term expectedType

/-- Generate typed C/M/P/S vector literals for BN254 while elaborating the
surrounding module. The generator executes once for this term; later uses see
ordinary vector data and do not rerun it. -/
elab "poseidon_parameters% " widthSyntax:num nPartialSyntax:num : term <= expectedType => do
  let some width := Syntax.isNatLit? widthSyntax
    | throwErrorAt widthSyntax "expected a literal state width"
  let some nPartial := Syntax.isNatLit? nPartialSyntax
    | throwErrorAt nPartialSyntax "expected a literal partial-round count"
  elabPoseidonParameters bn254Config width nPartial expectedType

/-- Generate typed C/M/P/S vector literals for an explicit `(prime, fieldSize)`
field configuration while elaborating the surrounding module. -/
elab "poseidon_parameters% " "(" primeSyntax:num "," fieldSizeSyntax:num ")"
    widthSyntax:num nPartialSyntax:num : term <= expectedType => do
  let some prime := Syntax.isNatLit? primeSyntax
    | throwErrorAt primeSyntax "expected a literal prime modulus"
  let some fieldSize := Syntax.isNatLit? fieldSizeSyntax
    | throwErrorAt fieldSizeSyntax "expected a literal field bit-size"
  let some width := Syntax.isNatLit? widthSyntax
    | throwErrorAt widthSyntax "expected a literal state width"
  let some nPartial := Syntax.isNatLit? nPartialSyntax
    | throwErrorAt nPartialSyntax "expected a literal partial-round count"
  elabPoseidonParameters { prime, fieldSize } width nPartial expectedType

end Specs.Poseidon.ParameterGeneration
