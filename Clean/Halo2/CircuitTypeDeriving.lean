module

public import Clean.Utils.Tactics.ProvableStructDeriving
public import Clean.Halo2.Provable

@[expose] public section

/-!
Registers `deriving CircuitType` for Halo2 structures mixing provable types with
prover-only hints, using `Placed` cell environments, together with `circuit_norm`
evaluation bridges for derived instances.
-/

namespace Halo2

/-- Marker for derived halo2 `CircuitType`s, mirroring main Clean's
`DerivedCircuitType`: the eval bridges below hand `circuit_norm` the reduction from
the generic `Eval` calls to the derived instance's field-wise evaluators. -/
class DerivedCircuitType (M : TypeMap) extends CircuitType M

namespace DerivedCircuitType
variable {M : TypeMap} {F : Type} [FiniteField F] [DerivedCircuitType M]

@[circuit_norm]
theorem eval_verifier (env : Placed Environment F) :
    @Eval.eval (Placed Environment F) (Var M F) (Value M F)
      (CircuitType.verifierEval M) env
      = CircuitTypeOver.evalVerifier env := by rfl'

@[circuit_norm]
theorem eval_prover (env : Placed ProverEnvironment F) :
    @Eval.eval (Placed ProverEnvironment F) (Var M F) (ProverValue M F)
      (CircuitType.proverEval M) env
      = CircuitTypeOver.evalProver env := by rfl'

end DerivedCircuitType

end Halo2

namespace ProvableStructDeriving

meta section

open Lean Elab Command

/-- Halo2's profile (`Placed Environment`/`Placed ProverEnvironment`). -/
def halo2CircuitTypeProfile : CircuitTypeProfile where
  classConst := ``Halo2.CircuitType
  varConst := ``Halo2.Var
  valueConst := ``Halo2.Value
  proverValueConst := ``Halo2.ProverValue
  derivedConst := ``Halo2.DerivedCircuitType

/-- Halo2's `deriving CircuitType`. -/
def halo2CircuitTypeDerivingHandler (declNames : Array Name) : CommandElabM Bool :=
  circuitTypeDerivingHandlerWith halo2CircuitTypeProfile declNames

initialize registerDerivingHandler ``Halo2.CircuitType halo2CircuitTypeDerivingHandler

end

end ProvableStructDeriving
