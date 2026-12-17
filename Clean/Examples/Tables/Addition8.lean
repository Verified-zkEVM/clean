module

public import Clean.Utils.Vector
public import Clean.Circuit.Extensions
public import Clean.Table.Theorems
public import Clean.Gadgets.Addition8.Addition8

@[expose] public section

open Clean

namespace Tables.Addition8
open Gadgets
variable {p : ℕ} [Fact p.Prime]
variable [p_large_enough: Fact (p > 512)]

structure RowType (F : Type) where
  x: F
  y: F
  z: F

instance : ProvableType RowType where
  size := 3
  toElements x := #v[x.x, x.y, x.z]
  fromElements v :=
    let ⟨ .mk [x, y, z], _ ⟩ := v
    ⟨ x, y, z ⟩

def add8Inline : SingleRowConstraint RowType (F p) := do
  let row ← TableConstraint.getCurrRow
  lookup ByteTable row.x
  lookup ByteTable row.y
  let z ← Gadgets.Addition8.circuit { x := row.x, y := row.y }
  assign (.curr 2) z

def add8Table : List (TableOperation RowType (F p)) := [
  .everyRow add8Inline
]

def Spec_add8 {N : ℕ} (trace : TraceOfLength (F p) RowType N) : Prop :=
  trace.ForAllRowsOfTrace (fun row => (row.z.val = (row.x.val + row.y.val) % 256))

lemma add8Inline_assignment_vars :
    (add8Inline (p:=p)).finalAssignment.vars =
      #v[Cell.input ⟨0, 0⟩, Cell.input ⟨0, 1⟩, Cell.input ⟨0, 2⟩, Cell.input ⟨0, 2⟩, Cell.aux 1] := by
  dsimp +instances only [add8Inline, TableConstraint.finalAssignment, table_assignment_norm, circuit_norm,
    Gadgets.Addition8.circuit, pure, MonadLift.monadLift, explicit_provable_type]
  simp only [Vector.mapFinRange_succ, Vector.mapFinRange_zero]
  rfl

lemma add8Inline_assignment : (add8Inline (p:=p)).finalAssignment =
    { offset := 5, aux_length := 2,
      vars := #v[Cell.input ⟨0, 0⟩, Cell.input ⟨0, 1⟩, Cell.input ⟨0, 2⟩, Cell.input ⟨0, 2⟩, Cell.aux 1] } := by
  rw [← add8Inline_assignment_vars (p:=p)]
  rfl

lemma add8_vars (row : Row (F p) RowType) (aux_env : ProverEnvironment (F p)) :
    let env := add8Inline.windowEnv ⟨<+> +> row, rfl⟩ aux_env;
    env.get 0 = row.x ∧
    env.get 1 = row.y ∧
    env.get 3 = row.z := by
  intro env
  simp only [env, windowEnv, add8Inline_assignment, add8Inline_assignment_vars]
  refine ⟨?_, ?_, ?_⟩
  all_goals rfl

def formalAdd8Table : FormalTable (F p) RowType := {
  constraints := add8Table,
  Spec trace _ := Spec_add8 trace,
  soundness := by
    intro N trace envs _
    simp [table_norm, add8Table, Spec_add8]
    induction trace.val with
    | empty => simp [table_norm]
    | cons rest row ih =>
        -- get rid of induction hypothesis
        simp only [table_norm]
        rintro ⟨ h_holds, h_rest ⟩
        suffices h' : row.z.val = (row.x.val + row.y.val) % 256 from ⟨ h', ih h_rest ⟩
        clear ih h_rest

        -- simplify constraints

        -- first, abstract away `env` to avoid blow-up of expression size
        let env := add8Inline.windowEnv ⟨<+> +> row, rfl⟩ (envs.toEnvironment 0 rest.len)
        change ConstraintsHold.Soundness env.toEnvironment _ at h_holds
        have ⟨ h_x_env, h_y_env, h_z_env ⟩ := add8_vars row (envs.toEnvironment 0 rest.len)

        simp only [add8Inline, circuit_norm, table_norm, table_assignment_norm,
          pure, MonadLift.monadLift, Gadgets.Addition8.circuit] at h_holds
        simp only [circuit_norm, varFromOffset, Vector.mapRange] at h_holds
        simp only [explicit_provable_type, circuit_norm, ByteTable] at h_holds
        rw [h_x_env, h_y_env, h_z_env] at h_holds
        obtain ⟨ lookup_x, lookup_y, h_add ⟩ := h_holds
        exact h_add ⟨ lookup_x, lookup_y ⟩
}

end Tables.Addition8
