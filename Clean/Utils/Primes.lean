module

public import Mathlib.Data.ZMod.Basic
import CompPoly.Fields.PrattCertificate
import Mathlib.Tactic.NormNum
meta import CompPoly.Fields.PrattCertificate

@[expose] public section

def p1009 := 1009
def pBabybear := 15 * 2^27 + 1
def pMersenne := 2^31 - 1
def pSHA256 := 2^34 + 25  -- 34-bit prime, p > 2^33 for SHA256 Add32 soundness

instance prime1009 : Fact (p1009.Prime) := ⟨by unfold p1009; pratt⟩
instance primeBabybear : Fact (pBabybear.Prime) := ⟨by unfold pBabybear; pratt⟩
instance primeMersenne : Fact (pMersenne.Prime) := ⟨by unfold pMersenne; pratt⟩
instance primeSHA256 : Fact (pSHA256.Prime) := ⟨by unfold pSHA256; pratt⟩

instance : Fact (pSHA256 > 2^33) := ⟨by norm_num [pSHA256]⟩
instance : Fact (pBabybear > 512) := ⟨by norm_num [pBabybear]⟩
instance : Fact (pBabybear > 2^16 + 2^8) := ⟨by norm_num [pBabybear]⟩
instance : Fact (pMersenne > 512) := ⟨by norm_num [pMersenne]⟩
instance : Fact (pMersenne > 2^16 + 2^8) := ⟨by norm_num [pMersenne]⟩
