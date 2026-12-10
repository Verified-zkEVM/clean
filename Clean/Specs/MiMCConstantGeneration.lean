/-
Deterministic Keccak-256 constant generation for MiMC7 and MiMC-Sponge, matching
`iden3/circomlib` (`mimc.circom` and `mimcsponge.circom`).
-/
module

public import Clean.Specs.Keccak256

@[expose] public section

namespace Specs.MiMC.ConstantGeneration

/-- Interpret a 32-byte Keccak-256 digest as a big-endian natural number. -/
def bytesToNatBE (bytes : Vector UInt8 32) : ℕ :=
  bytes.toArray.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Generate `nRounds` raw 256-bit MiMC round constants by iterating `Specs.Keccak256.keccak256Bytes`
from `keccak256(seed)`. Matches `iden3/circomlib`:
- `c[0] = 0`
- `h₀ = keccak256(seed.toUTF8)`
- `hᵢ = keccak256(hᵢ₋₁)` and `c[i] = bytesToNatBE hᵢ` for `1 ≤ i < nRounds`
- when `zeroLast = true` (`MiMCSponge`), `c[nRounds - 1] = 0`. -/
def generateConstants (seed : String) (nRounds : ℕ) (zeroLast : Bool := false) : Array ℕ := Id.run do
  if nRounds = 0 then return #[]
  let mut out : Array ℕ := #[0]
  let mut h := Specs.Keccak256.keccak256Bytes seed.toUTF8.data
  for i in [1:nRounds] do
    if zeroLast && i + 1 = nRounds then
      out := out.push 0
    else
      h := Specs.Keccak256.keccak256Bytes h.toArray
      out := out.push (bytesToNatBE h)
  return out

end Specs.MiMC.ConstantGeneration
