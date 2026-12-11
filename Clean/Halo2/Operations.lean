module

public import Clean.Halo2.Configure
public import Clean.Halo2.KeygenAttr
public import Clean.Halo2.Provable
public import Clean.Halo2.WitnessIR

@[expose] public section

/-!
Halo2 synthesize-layer operations at both region (`RegionOperation`) and layouter
(`Operation`) levels, together with their `Constraints` and `ExtendsWitnesses`
semantics. Subcircuit calls append raw operation lists while keeping the call
boundary folded for compositional parent proofs.
-/

namespace Halo2

variable {F : Type}

/-- An operation inside a region, at region-local rows. A region-level subcircuit call
appends the child fragment's operations (sharing the caller's region). Consistency of
subcircuit cells with the ambient region (`SubcircuitsConsistent` in main Clean) is
maintained by the circuit monad and ported with the formal-circuit layer. -/
inductive RegionOperation (F : Type) where
  /-- Witness a value into an advice cell at a local row. Rust: `region.assign_advice`.
  Adds no constraint. -/
  | assignAdvice : Column .advice → ℕ → WitgenIR F 1 → RegionOperation F
  /-- Assign a fixed cell. Rust: `region.assign_fixed`. Pins the fixed column's value
  (fixed values are circuit data; the assignment is checked by the semantics and feeds
  the VK's fixed columns). -/
  | assignFixed : Column .fixed → ℕ → F → RegionOperation F
  /-- Enable a gate at a local row. Rust: `selector.enable(region, offset)`. Records the
  activation of `gate.selector` and carries `gate.constraints` for semantics. -/
  | enableGate : Gate F → ℕ → RegionOperation F
  /-- Enable a lookup argument at a local row (the dual of `enableGate`). There is no
  single Rust method: a gadget "enables a lookup at a row" by enabling the complex
  selector(s) its input expressions are gated on; in the port
  `enableLookup arg enabled row` is the sugar the gadget's `synthesize` emits alongside
  those `enable`s. Carries the registered `LookupArgument` (its input/table tuples) for
  semantics plus `enabled`, the selectors turned on at *this* row. Unlike a gate — whose
  polynomials only ever contain its own single selector — a lookup input's gating
  selectors genuinely vary per enabled row (range-check: `q_lookup = 1` at every
  participating row, but `q_running` is 1 only at running-sum rows and 0 at short rows,
  selecting *which* word is looked up — `lookup-design.md` §1.4). So the activation
  valuation is the per-row `enabled ↦ 1, rest ↦ 0`, not a fixed own-selector device. -/
  | enableLookup : LookupArgument F → List Selector → ℕ → RegionOperation F
  /-- Copy constraint between two (possibly cross-region) cells.
  Rust: `region.constrain_equal`. -/
  | constrainEqual : Cell → Cell → RegionOperation F
  /-- Copy constraint against the constants column. Rust: `region.constrain_constant`. -/
  | constrainConstant : Cell → F → RegionOperation F
  /-- Copy constraint between a cell and an instance-column row, recorded inside the
  region (Rust: the copy half of `region.assign_advice_from_instance`). The instance row
  is absolute. Rust's fused `assign_advice_from_instance` is monad sugar — an
  `assignAdvice` witnessing the instance value plus this copy; see `Basic.lean`. -/
  | constrainInstance : Cell → Column .instance → ℕ → RegionOperation F

abbrev RegionOperations (F : Type) := List (RegionOperation F)

/-- A layouter-level operation: regions, instance copies, table loads. Subcircuit calls
contribute no operation of their own — they append the child gadget's operations. -/
inductive Operation (F : Type) where
  /-- A named region containing region-level operations. The region's index is not
  stored: like Clean's offsets, indices are recomputed by the semantics while folding. -/
  | region : String → RegionOperations F → Operation F
  /-- Copy constraint between a cell and an instance-column row.
  Rust: `layouter.constrain_instance`. -/
  | constrainInstance : Cell → Column .instance → ℕ → Operation F
  /-- Load a lookup table: fill a `TableColumn` (a fixed column) with `values` at absolute
  rows `[0, values.length)`, then default-fill every remaining usable row with the row-0
  value. Rust: `layouter.assign_table` (`table_layouter.rs`) + the floor planner's
  `fill_from_row` default-fill (`single_pass.rs:176-182`). Addresses absolute rows, so it
  is a layouter-level op, not a region op. See `lookup-design.md` §2.4. -/
  | loadTable : TableColumn → List F → Operation F

abbrev Operations (F : Type) := List (Operation F)
/-- Number of region indices a list of operations consumes (the `localLength`
analogue) — computed, not cached; per-circuit lemmas evaluate it to a literal. -/
def Operations.regionCount : Operations F → ℕ
  | [] => 0
  | .region _ _ :: ops => 1 + Operations.regionCount ops
  | .constrainInstance _ _ _ :: ops => Operations.regionCount ops
  | .loadTable _ _ :: ops => Operations.regionCount ops
section Semantics
variable [FiniteField F]

/-- Read a (possibly foreign) cell. NOT `@[circuit_norm]` (normal-form unification,
mirroring `AssignedCell.eval`): abstract cell reads stay folded; known-kind cells
reduce to the typed accessors via the `eval_of_*` rules below, so copy constraints
line up with the query/assigned-cell paths at the `env.advice` spelling. -/
def Cell.eval (place : RegionIndex → ℕ) (env : Environment F) (c : Cell) : F :=
  env.get c.column (c.row place : ℤ)

omit [FiniteField F] in
/-- An assigned cell's `Cell.eval` is its `AssignedCell.eval` — ONE canonical folded
atom for abstract cell reads (copy constraints arrive at `Cell.eval x.cell`,
witness/assign facts at `AssignedCell.eval x`; without this they are separate folded
spellings that simp cannot cross). -/
@[circuit_norm]
lemma Cell.eval_cell [Field F] (place : RegionIndex → ℕ) (env : Environment F)
    (c : AssignedCell F) :
    Cell.eval place env c.cell = AssignedCell.eval place env c := rfl

omit [FiniteField F] in
@[circuit_norm]
lemma Cell.eval_of_advice (place : RegionIndex → ℕ) (env : Environment F)
    (self : RegionIndex) (row : ℕ) (col : Column .advice) :
    Cell.eval place env (.of self row col)
      = env.advice col ((place self + row : ℕ) : ℤ) := rfl

omit [FiniteField F] in
@[circuit_norm]
lemma Cell.eval_of_fixed (place : RegionIndex → ℕ) (env : Environment F)
    (self : RegionIndex) (row : ℕ) (col : Column .fixed) :
    Cell.eval place env (.of self row col)
      = env.fixed col ((place self + row : ℕ) : ℤ) := rfl

omit [FiniteField F] in
@[circuit_norm]
lemma Cell.eval_of_inst (place : RegionIndex → ℕ) (env : Environment F)
    (self : RegionIndex) (row : ℕ) (col : Column .instance) :
    Cell.eval place env (.of self row col)
      = env.inst col (row : ℤ) := rfl

/-- Constraints of one region operation, for a region with index `self`. A subcircuit
call's constraints are the *opaque chunk* `RegionOperations.Constraints … <folded child
ops>` — the proof boundary: parent hypotheses keep the chunk folded, and the per-circuit
forward lemmas (formal-circuit layer) rewrite it to the child's `Assumptions → Spec`. -/
def RegionOperation.Constraints (place : RegionIndex → ℕ) (self : RegionIndex)
    (env : Environment F) : RegionOperation F → Prop
  | .assignAdvice _ _ _ => True
  | .assignFixed col row v => env.get col (place self + row : ℕ) = v
  | .enableGate gate row =>
      -- compiled polys vanish under `own selector ↦ 1`; sound because genuine selectors
      -- never occur in a foreign gate's polynomials (see halo2-selector-survey.md).
      -- `List.Forall` (not `∀ c ∈ …`) so `circuit_norm` reduces it to a clean conjunction.
      gate.constraints.Forall fun c =>
        c.poly.eval (Query.eval env (fun i => if i = gate.selector.index then 1 else 0)
          (place self + row : ℕ)) = 0
  | .enableLookup arg enabled row =>
      -- membership (not permutation): the input tuple at this row equals the table tuple
      -- at *some* usable table row (`lookup-design.md` §2.2). The witness is bounded by
      -- `env.usableRows` for faithfulness: the prover truncates the input expression and
      -- builds the table multiset over `usable_rows = n − (blinding + 1)` only
      -- (`lookup/prover.rs:573-585`), so blinding rows never participate on either side.
      -- ℕ-with-cast spelling: table rows share the `(↑(n : ℕ) : ℤ)` row normal form of
      -- all other reads. Inputs are evaluated under the local activation valuation
      -- `enabled ↦ 1, rest ↦ 0` — which selectors are on at this row decides *which* word
      -- the gated input expression reduces to (running-sum vs short row, §1.4). The table
      -- side is selector-free (`tablesFree`) and read under no activation: this row's
      -- enables say nothing about the selectors at `tableRow`.
      ∃ tableRow : ℕ, tableRow < env.usableRows ∧
        arg.inputs.map (Expression.eval (Query.eval env
          (fun i => if i ∈ enabled.map Selector.index then 1 else 0) (place self + row : ℕ)))
        = arg.tables.map (Expression.eval (Query.eval env (fun _ => 0) (tableRow : ℤ)))
  | .constrainEqual a b => a.eval place env = b.eval place env
  | .constrainConstant a v => a.eval place env = v
  | .constrainInstance cell instCol instRow =>
      cell.eval place env = env.get instCol (instRow : ℤ)

/-- Constraints of a list of region operations. -/
def RegionOperations.Constraints (place : RegionIndex → ℕ) (self : RegionIndex)
    (env : Environment F) : RegionOperations F → Prop
  | [] => True
  | op :: ops =>
      op.Constraints place self env ∧ RegionOperations.Constraints place self env ops

/-- A loaded lookup-table column: rows `[0, values.length)` hold the values and, for a nonempty
load, every further usable row holds the row-0 value. The `loadTable` arm of `Constraints` is
exactly this (`constraints_loadTable_iff`). -/
abbrev TableLoaded (env : Environment F) (tbl : TableColumn) (values : List F) : Prop :=
  (∀ r : ℕ, r < values.length → env.fixed tbl.inner (r : ℤ) = values[r]!) ∧
  (values ≠ [] → ∀ r : ℕ, values.length ≤ r → r < env.usableRows →
    env.fixed tbl.inner (r : ℤ) = values[0]!)

/--
Ground truth: what it means that "constraints hold" on a sequence of operations,
*including* all constraints inside subcircuits (their ops are appended into the list).
The single satisfaction predicate (issue #358 — no separate `Soundness`/`Completeness`
views): `place` is the region placement (the analogue of main Clean's `offset`,
instantiated at top level with the floor planner's output), `i` the index of the next
region (threaded like Clean's offset). A folded subcircuit chunk in the middle of a
parent's list is isolated by `constraints_append`, advancing the region counter by the
chunk's `regionCount`.
-/
def Constraints (place : RegionIndex → ℕ) (env : Environment F) :
    Operations F → (i : RegionIndex) → Prop
  | [], _ => True
  | .region _ ops' :: ops, i =>
      ops'.Constraints place i env ∧ Constraints place env ops (i + 1)
  | .constrainInstance cell col row :: ops, i =>
      cell.eval place env = env.get col row ∧ Constraints place env ops i
  | .loadTable tbl values :: ops, i =>
      -- explicit block: rows `[0, values.length)` hold the loaded values
      (∀ r : ℕ, r < values.length → env.fixed tbl.inner (r : ℤ) = values[r]!) ∧
      -- default-fill (`lookup-design.md` §1.3.1): unused usable rows carry the row-0 value.
      -- Conditional on `values ≠ []` so an empty load imposes no bogus default.
      (values ≠ [] → ∀ r : ℕ, values.length ≤ r → r < env.usableRows →
        env.fixed tbl.inner (r : ℤ) = values[0]!) ∧
      Constraints place env ops i

/-- The witness condition for completeness: the environment assigns each advice cell
the value computed by its witness program (main Clean: `ExtendsVector`), and each fixed
cell the value the circuit assigns. The `assignFixed` clause mirrors its `Constraints`
equation — like `loadTable`'s witness clause (`ExtendsWitnesses` below): fixed-column
contents are circuit data the honest environment carries, so a completeness proof can
discharge the corresponding constraint (they are keygen-time assignments, not prover
witness choices). -/
def RegionOperation.ExtendsWitness (place : RegionIndex → ℕ) (self : RegionIndex)
    (env : ProverEnvironment F) : RegionOperation F → Prop
  | .assignAdvice col row compute =>
      env.get col (place self + row : ℕ) = (compute.eval ⟨place, env⟩)[0]
  | .assignFixed col row v => env.get col (place self + row : ℕ) = v
  | _ => True

/-- Witness condition for a list of region operations. -/
def RegionOperations.ExtendsWitnesses (place : RegionIndex → ℕ) (self : RegionIndex)
    (env : ProverEnvironment F) : RegionOperations F → Prop
  | [] => True
  | op :: ops =>
      op.ExtendsWitness place self env ∧ RegionOperations.ExtendsWitnesses place self env ops

/-- All-regions witness condition, threading the region counter like `Constraints`. -/
def ExtendsWitnesses (place : RegionIndex → ℕ) (env : ProverEnvironment F) :
    Operations F → (i : RegionIndex) → Prop
  | [], _ => True
  | .region _ ops' :: ops, i =>
      ops'.ExtendsWitnesses place i env ∧ ExtendsWitnesses place env ops (i + 1)
  | .constrainInstance _ _ _ :: ops, i => ExtendsWitnesses place env ops i
  | .loadTable tbl values :: ops, i =>
      -- The honest prover's environment holds exactly that column content: the explicit
      -- block plus the row-0 default-fill over the usable rows. Discharges the `loadTable`
      -- `Constraints` in the completeness proof of a table loader. See `lookup-design.md` §2.4.
      (∀ r : ℕ, r < values.length → env.fixed tbl.inner (r : ℤ) = values[r]!) ∧
      (values ≠ [] → ∀ r : ℕ, values.length ≤ r → r < env.usableRows →
        env.fixed tbl.inner (r : ℤ) = values[0]!) ∧
      ExtendsWitnesses place env ops i

theorem constraints_loadTable_iff (place : RegionIndex → ℕ) (env : Environment F)
    (tbl : TableColumn) (values : List F) (ops : Operations F) (i : RegionIndex) :
    Constraints place env (.loadTable tbl values :: ops) i ↔
      TableLoaded env tbl values ∧ Constraints place env ops i := by
  simp only [Constraints, TableLoaded, and_assoc]

end Semantics

end Halo2
