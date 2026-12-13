module

import Clean.Meta.AxiomCheck
import all Clean.Meta.Tests.AxiomCheck

/-! A compiled override invalidates every subsequent pin, including unrelated ones. -/

@[expose] public section

-- An imported theorem has private native auxiliaries.
assert_axioms PinTest.both +native(PinTest.first, PinTest.second)
assert_computable PinTest.withProof +choice

-- The toolchain's overrides are ambient only when the target is another declaration.
/-- error: Nat.add has a compiled-body override (@[extern]) -/
#guard_msgs in
assert_computable Nat.add

/-- error: Nat.add has a compiled-body override (@[extern]) -/
#guard_msgs in
assert_axioms Nat.add

def OverrideTest.other : Nat := 2

@[implemented_by OverrideTest.other] def OverrideTest.data : Nat := 1

/-- error: OverrideTest.data has a compiled-body override (@[implemented_by]) -/
#guard_msgs in
assert_axioms OverrideTest.data

/-- error: OverrideTest.data has a compiled-body override (@[implemented_by]) -/
#guard_msgs in
assert_computable OverrideTest.data

theorem OverrideTest.certificate : OverrideTest.data ≤ 2 := by native_decide

/-- error: Cannot pin OverrideTest.certificate with compiled-body overrides in scope:
OverrideTest.data (@[implemented_by]) -/
#guard_msgs (whitespace := lax) in
assert_axioms OverrideTest.certificate +native(OverrideTest.certificate)

def OverrideTest.wrapper := OverrideTest.data

/-- error: Cannot pin OverrideTest.wrapper with compiled-body overrides in scope:
OverrideTest.data (@[implemented_by]) -/
#guard_msgs (whitespace := lax) in
assert_computable OverrideTest.wrapper

@[extern "clean_test_override"] private def OverrideTest.foreign : Nat := 1

/-- error: OverrideTest.foreign has a compiled-body override (@[extern]) -/
#guard_msgs in
assert_axioms OverrideTest.foreign

/-- error: OverrideTest.foreign has a compiled-body override (@[extern]) -/
#guard_msgs in
assert_computable OverrideTest.foreign

/-- error: Cannot pin PinTest.first with compiled-body overrides in scope:
OverrideTest.data (@[implemented_by]), OverrideTest.foreign (@[extern]) -/
#guard_msgs (whitespace := lax) in
assert_axioms PinTest.first +native(PinTest.first)
