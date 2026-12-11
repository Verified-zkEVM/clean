import Clean.Examples.FemtoCairo.Types
import Clean.Examples.FemtoCairo.Spec
import Clean.Examples.FemtoCairo.FemtoCairo
import Clean.Utils.SourceSinkPath
import Clean.Examples.PicoCairoMultiplicity.Types
import Clean.Examples.PicoCairoMultiplicity.Helpers
import Clean.Examples.PicoCairoMultiplicity.AddInstruction
import Clean.Examples.PicoCairoMultiplicity.MulInstruction
import Clean.Examples.PicoCairoMultiplicity.LoadStateInstruction
import Clean.Examples.PicoCairoMultiplicity.StoreStateInstruction
import Clean.Examples.PicoCairoMultiplicity.ExecutionBundle
import Clean.Examples.PicoCairoMultiplicity.TraceExecution

/-!
FemtoCairo-like VM example using multiplicity-based state transitions (source `-1`,
destination `+1`, initial `+1`, final `-1`) and `SourceSinkPath.exists_path_from_source_to_sink`
to prove valid trace existence without step timestamps.
-/
