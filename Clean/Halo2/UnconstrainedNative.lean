module

public import Clean.Halo2.Provable
public import Clean.Halo2.Basic

@[expose] public section

/-!
Halo2 `Eval` forwarding instances for `UnconstrainedNative`, the closure-backed
prover hint type for genuinely external prover inputs with no in-circuit source cell.
(Values derivable from an already-witnessed cell should be computed from that cell
rather than passed as `UnconstrainedNative`.)
-/

namespace Halo2

variable {F : Type} [FiniteField F] {Hint : Type}

/-! ## The shared mechanism at the halo2 environments

Forwarding instances helping instance search through the defeq `Var (UnconstrainedNative
Hint) F = (Placed ProverEnvironment F → Hint)` — the halo2 counterparts of main Clean's
`VerifierEval`/`ProverEval` forwarders in `Clean/Circuit/CircuitType.lean`. -/

instance : Eval (Placed Environment F) (Placed ProverEnvironment F → Hint) Unit :=
  CircuitType.verifierEval (UnconstrainedNative Hint)

instance : Eval (Placed ProverEnvironment F) (Placed ProverEnvironment F → Hint) Hint :=
  CircuitType.proverEval (UnconstrainedNative Hint)

/-! ## Compile-time checks -/

/-- The halo2 `Var` view of an `UnconstrainedNative` input is a function of the *placed
prover environment* — the same shape the `.native` witness closures receive. -/
example : Var (UnconstrainedNative Hint) F = (Placed ProverEnvironment F → Hint) := rfl

/-- The verifier view erases to `Unit`. -/
example : Value (UnconstrainedNative Hint) F = Unit := rfl

/-- The prover view is the hint itself. -/
example : ProverValue (UnconstrainedNative Hint) F = Hint := rfl

/-- Prover-side evaluation applies the hint program to the placed prover environment. -/
example (env : Placed ProverEnvironment F) (v : Placed ProverEnvironment F → Hint) :
    eval env v = v env := by with_unfolding_all rfl

/-- Verifier-side evaluation is trivial. -/
example (env : Placed Environment F) (v : Placed ProverEnvironment F → Hint) :
    eval env v = () := rfl

end Halo2
