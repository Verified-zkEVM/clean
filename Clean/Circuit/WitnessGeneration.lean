module

public import Clean.Circuit.Theorems

@[expose] public section

namespace Clean

/-!
Linear-time `Array`-backed witness generation (`FlatOperation.witgen` and
`Circuit.witgen`), proved equivalent to the reference `FlatOperation.dynamicWitnesses`
(`witgen_eq_dynamicWitnesses`) with `UsesLocalWitnesses` transfer corollaries.
-/

variable {F : Type} [FiniteField F] {α : Type}

/-- Build a `ProverEnvironment` from a witness array (O(1) reads), prover data and a prover hint.
Array-backed counterpart of `ProverEnvironment.fromList`. -/
def ProverEnvironment.fromArray (witnesses : Array F) (data : ProverData F)
    (hint : ProverHint F) : ProverEnvironment F where
  get i := witnesses[i]?.getD 0
  data
  hint

theorem ProverEnvironment.fromArray_eq_fromList (witnesses : Array F) (data : ProverData F)
    (hint : ProverHint F) :
    ProverEnvironment.fromArray witnesses data hint = .fromList witnesses.toList data hint := by
  simp only [ProverEnvironment.fromArray, ProverEnvironment.fromList, Array.getElem?_toList]

namespace FlatOperation

/-- One step of array-backed witness generation: a witness operation appends its
values, computed against the environment of all witnesses so far; other operations
leave the array unchanged. -/
def witgenStep (data : ProverData F) (hint : ProverHint F) (acc : Array F) :
    FlatOperation F → Array F
  | .witness _ code => acc ++ (code.eval (.fromArray acc data hint)).toArray
  | .assert _ | .lookup _ | .interact _ => acc

/--
Array-backed witness generation: a single linear fold over the operations.
Computes the same witnesses as `dynamicWitnesses` (theorem
`witgen_eq_dynamicWitnesses`), without the quadratic list overhead.
-/
def witgen (data : ProverData F) (hint : ProverHint F) (ops : List (FlatOperation F))
    (init : Array F) : Array F :=
  ops.foldl (witgenStep data hint) init

lemma witgenStep_toList (data : ProverData F) (hint : ProverHint F) (acc : Array F)
    (op : FlatOperation F) :
    (witgenStep data hint acc op).toList
      = acc.toList ++ op.dynamicWitness data hint acc.toList := by
  cases op <;>
    simp [witgenStep, dynamicWitness, ProverEnvironment.fromArray_eq_fromList, Vector.toList]

/-- The array-backed interpreter agrees with the list-backed reference semantics. -/
theorem witgen_eq_dynamicWitnesses (data : ProverData F) (hint : ProverHint F)
    (ops : List (FlatOperation F)) (init : Array F) :
    witgen data hint ops init = (dynamicWitnesses ops data hint init.toList).toArray := by
  induction ops generalizing init with
  | nil => simp [witgen, dynamicWitnesses]
  | cons op ops ih =>
    simp only [witgen, List.foldl_cons] at ih ⊢
    rw [ih, dynamicWitnesses_cons, witgenStep_toList]

end FlatOperation

namespace Circuit

/--
Fast witness generation for a circuit: array-backed, single linear pass.

`init` provides the witnesses below the circuit's starting offset (typically the
inputs); the result extends it with all witnesses created by the circuit.
-/
def witgen (circuit : Circuit F α) (data : ProverData F) (hint : ProverHint F)
    (init : Array F := #[]) : Array F :=
  FlatOperation.witgen data hint (circuit.operations init.size).toFlat init

/-- `Circuit.witgen` builds exactly the environment of `Circuit.proverEnvironment`. -/
theorem witgen_proverEnvironment (circuit : Circuit F α) (data : ProverData F)
    (hint : ProverHint F) (init : Array F) :
    ProverEnvironment.fromArray (circuit.witgen data hint init) data hint
      = circuit.proverEnvironment data hint init.toList := by
  rw [proverEnvironment, witgen, ProverEnvironment.fromArray_eq_fromList,
    FlatOperation.witgen_eq_dynamicWitnesses]
  simp

/--
If a circuit has computable witnesses, the environment built from `Circuit.witgen`
uses the circuit's local witnesses — i.e., array-backed witness generation is honest.
-/
theorem witgen_usesLocalWitnesses (circuit : Circuit F α) (data : ProverData F)
    (hint : ProverHint F) (init : Array F)
    (h_computable : ∀ env env', circuit.ComputableWitnesses init.size env env') :
    (ProverEnvironment.fromArray (circuit.witgen data hint init) data hint)
      |>.UsesLocalWitnesses init.size (circuit.operations init.size) := by
  rw [witgen_proverEnvironment]
  have h := circuit.proverEnvironment_usesLocalWitnesses data hint init.toList
  simp only [Array.length_toList] at h
  exact h h_computable

end Circuit

end Clean
