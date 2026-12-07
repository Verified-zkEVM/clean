module

public import Mathlib.Data.ZMod.Basic
public import CompPoly.Fields.BN254.Basic
public import CompPoly.Fields.BLS12_381.Basic

public meta import CompPoly.Fields.BN254.Basic
public meta import CompPoly.Fields.BLS12_381.Basic

import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Pairing-friendly curve scalar field primes

Exposes the BN254 and BLS12-381 scalar field primes from `CompPoly` (with their Pratt primality
certificates) together with bound `Fact` instances used by Circomlib gadgets and backends.
Kept separate from `Clean.Utils.Primes` so lightweight modules that only need small test primes do
not transitively import `CompPoly.Fields.PrattCertificate`.
-/

abbrev pBN254 := BN254.scalarFieldSize
abbrev pBLS12_381 := BLS12_381.scalarFieldSize

instance : Fact (pBN254 > 2) := ⟨by norm_num [pBN254, BN254.scalarFieldSize]⟩
instance : Fact (pBN254 > 2^253) := ⟨by norm_num [pBN254, BN254.scalarFieldSize]⟩
instance : Fact (pBN254 < 2^254) := ⟨by norm_num [pBN254, BN254.scalarFieldSize]⟩

instance : Fact (pBLS12_381 > 2) := ⟨by norm_num [pBLS12_381, BLS12_381.scalarFieldSize]⟩
instance : Fact (pBLS12_381 > 2^136) := ⟨by norm_num [pBLS12_381, BLS12_381.scalarFieldSize]⟩
instance : Fact (pBLS12_381 > 2^254) := ⟨by norm_num [pBLS12_381, BLS12_381.scalarFieldSize]⟩
instance : Fact (pBLS12_381 < 2^255) := ⟨by norm_num [pBLS12_381, BLS12_381.scalarFieldSize]⟩
