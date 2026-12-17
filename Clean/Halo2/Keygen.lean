module

public import Clean.Halo2.Keygen.RichExpression
public import Clean.Halo2.Keygen.CompressSelectors
public import Clean.Halo2.Keygen.FloorPlanner.ConstantAllocation
public import Clean.Halo2.Keygen.FloorPlanner.Simple
public import Clean.Halo2.Keygen.FloorPlanner.V1SortCorrectness
public import Clean.Halo2.Keygen.FloorPlanner.V1Evaluation
public import Clean.Halo2.Keygen.PdqsortCorrectness
public import Clean.Halo2.Keygen.PdqsortEvaluation
public import Clean.Halo2.Keygen.PdqsortCertify
public import Clean.Halo2.Keygen.SelectorBitsets
public import Clean.Halo2.Keygen.PlannerTrace
public import Clean.Halo2.Keygen.Projection
public import Clean.Halo2.Keygen.PinnedCs
public import Clean.Halo2.Keygen.Domain
public import Clean.Halo2.Keygen.Semantics
public import Clean.Halo2.Keygen.Layout
public import Clean.Halo2.Keygen.GateProjection

@[expose] public section

/-!
Aggregator for the circuit-side half of Halo2 `keygen_vk`: floor planning,
selector compression, query-index projection to `PinnedConstraintSystem`,
layout/permutation reconstruction, and evaluation-preservation theorems.
-/
