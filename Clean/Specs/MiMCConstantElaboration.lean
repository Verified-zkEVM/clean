/-
Term elaborator that runs `Specs.MiMC.ConstantGeneration.generateConstants` once during
elaboration and emits ordinary typed `Vector ℕ n` syntax, mirroring
`Clean/Specs/PoseidonParameterElaboration.lean`.
-/
module

public import Clean.Specs.MiMCConstantGeneration

public meta import Lean.Elab.Term
public meta import Clean.Specs.MiMCConstantGeneration

@[expose] public section

namespace Specs.MiMC.ConstantGeneration

open Lean Elab Term

meta def elabMiMCConstants (seed : String) (nRounds : ℕ) (zeroLast : Bool)
    (expectedType : Option Expr) : TermElabM Expr := do
  let values := generateConstants seed nRounds zeroLast
  let entries : Array (TSyntax `term) := values.map quote
  let term ← `(#v[$entries,*])
  elabTerm term expectedType

/-- Generate typed `Vector ℕ nRounds` MiMC round constants from `seed` via Keccak-256
during elaboration (with `c[0] = 0`). -/
elab "mimc_constants% " seedSyntax:str nRoundsSyntax:num : term <= expectedType => do
  let some seed := Syntax.isStrLit? seedSyntax
    | throwErrorAt seedSyntax "expected a string literal seed"
  let some nRounds := Syntax.isNatLit? nRoundsSyntax
    | throwErrorAt nRoundsSyntax "expected a literal round count"
  elabMiMCConstants seed nRounds false expectedType

/-- Generate typed `Vector ℕ nRounds` MiMC-Sponge round constants from `seed` via Keccak-256
during elaboration (with `c[0] = 0` and `c[nRounds - 1] = 0`). -/
elab "mimc_sponge_constants% " seedSyntax:str nRoundsSyntax:num : term <= expectedType => do
  let some seed := Syntax.isStrLit? seedSyntax
    | throwErrorAt seedSyntax "expected a string literal seed"
  let some nRounds := Syntax.isNatLit? nRoundsSyntax
    | throwErrorAt nRoundsSyntax "expected a literal round count"
  elabMiMCConstants seed nRounds true expectedType

end Specs.MiMC.ConstantGeneration
