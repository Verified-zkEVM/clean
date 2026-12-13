module

import Clean.Meta.AxiomCheck
import Clean.Meta.Tests.CompiledOverride

/-! Overrides in an imported module also invalidate unrelated pins. -/

def OverrideTest.unrelated : Nat := 1

/-- error: Cannot pin OverrideTest.unrelated with compiled-body overrides in scope:
OverrideTest.data (@[implemented_by]), OverrideTest.foreign (@[extern]) -/
#guard_msgs (whitespace := lax) in
assert_computable OverrideTest.unrelated

/-- error: Cannot pin OverrideTest.unrelated with compiled-body overrides in scope:
OverrideTest.data (@[implemented_by]), OverrideTest.foreign (@[extern]) -/
#guard_msgs (whitespace := lax) in
assert_axioms OverrideTest.unrelated
