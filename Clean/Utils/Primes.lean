module

public import Mathlib.Data.ZMod.Basic

-- `native_decide` compiles the decision procedure, so the instances it runs must also be
-- reachable from meta code.
public meta import Mathlib.Data.Nat.Prime.Defs
public meta import Mathlib.Basic.Logic.Basic
public meta import Mathlib.Algebra.Group.Nat.Defs

@[expose] public section

def p1009 := 1009
def pBabybear := 15 * 2^27 + 1
def pKoalabear := 127 * 2^24 + 1
def pMersenne := 2^31 - 1
def pSHA256 := 2^34 + 25  -- 34-bit prime, p > 2^33 for SHA256 Add32 soundness

instance prime1009 : Fact (p1009.Prime) := by native_decide
instance primeBabybear : Fact (pBabybear.Prime) := by native_decide
instance primeKoalabear : Fact (pKoalabear.Prime) := by native_decide
instance primeMersenne : Fact (pMersenne.Prime) := by native_decide
instance primeSHA256 : Fact (pSHA256.Prime) := by native_decide

instance : Fact (pSHA256 > 2^33) := by native_decide
instance : Fact (pBabybear > 512) := by native_decide
instance : Fact (pBabybear > 2^16 + 2^8) := by native_decide
instance : Fact (pKoalabear > 512) := by native_decide
instance : Fact (pKoalabear > 2^16 + 2^8) := by native_decide
instance : Fact (pMersenne > 512) := by native_decide

instance : Fact (pBabybear > 2^16 + 2^8) := by native_decide
instance : Fact (pMersenne > 2^16 + 2^8) := by native_decide
