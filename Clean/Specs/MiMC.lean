module

public import Clean.Utils.Field
public import Clean.Utils.Vector
public import Clean.Specs.MiMCConstantElaboration

@[expose] public section

/-!
# MiMC7 and MiMC-Feistel / MiMC-Sponge Specifications

Pure mathematical specifications for circomlib's MiMC7 (`mimc.circom`) and
MiMC-2n/n Feistel / Sponge (`mimcsponge.circom`) constructions over any prime field `F p`,
parameterized by the round constant vector.

The raw 256-bit Keccak-256 chain constants (`mimc7RawConstants`, `mimcSpongeRawConstants`)
are generated deterministically at elaboration time via `Specs.Keccak256.keccak256Bytes`
(mirroring `Clean/Specs/PoseidonConstants.lean`), and reduce modulo `p` via `Nat.cast` to give
both the exact BN254 circomlib constants and the corresponding BLS12-381 constants.
-/

namespace Specs.MiMC

section Generic
variable {p : ℕ} [Fact p.Prime]

/-- MiMC7 block cipher over `F p` with `nRounds` rounds and round constants `c`.
Round `0` uses constant `0` (matching `mimc.circom`); rounds `i > 0` use `c[i]`. -/
def mimc7 {nRounds : ℕ} (c : Vector (F p) nRounds) (xIn k : F p) : F p :=
  let s := Fin.foldl nRounds
    (fun state i => (k + state + if i.val = 0 then 0 else c[i]) ^ 7) xIn
  s + k

/-- MultiMiMC7 Miyaguchi-Preneel compression over `F p` (`mimc.circom`). -/
def multiMiMC7 {nInputs nRounds : ℕ} (c : Vector (F p) nRounds)
    (ins : Vector (F p) nInputs) (k : F p) : F p :=
  Fin.foldl nInputs (fun r i => r + ins[i] + mimc7 c ins[i] r) k

/-- MiMC-2n/n Feistel permutation over `F p` (`mimcsponge.circom`).
The first and last round constants are always `0`; intermediate rounds `0 < i < nRounds - 1`
use `c[i]`. The final round omits the Feistel swap, matching `MiMCFeistel`. -/
def mimcFeistel {nRounds : ℕ} (c : Vector (F p) nRounds) (xL xR k : F p) : F p × F p :=
  Fin.foldl nRounds (fun (l, r) i =>
    let ci : F p := if i.val = 0 ∨ i.val + 1 = nRounds then 0 else c[i]
    let t := k + l + ci
    let a := r + t ^ 5
    if i.val + 1 < nRounds then (a, l) else (l, a)) (xL, xR)

/-- MiMC-Sponge absorb phase for `nInputs ≥ 1` inputs. -/
def mimcSpongeAbsorb {nInputs nRounds : ℕ} (c : Vector (F p) nRounds)
    (ins : Vector (F p) nInputs) (k : F p) : F p × F p :=
  Fin.foldl nInputs (fun (l, r) i =>
    if i.val = 0 then mimcFeistel c ins[i] 0 k
    else mimcFeistel c (l + ins[i]) r k) (0, 0)

/-- State after `j` squeeze permutations starting from `s0`. -/
def mimcSpongeState {nRounds : ℕ} (c : Vector (F p) nRounds) (k : F p)
    (s0 : F p × F p) : ℕ → F p × F p
  | 0 => s0
  | j + 1 =>
    let prev := mimcSpongeState c k s0 j
    mimcFeistel c prev.1 prev.2 k

/-- MiMC-Sponge hash over `F p` (`mimcsponge.circom`) for `nInputs ≥ 1`, `nOutputs ≥ 1`. -/
def mimcSponge {nInputs nRounds nOutputs : ℕ} (c : Vector (F p) nRounds)
    (ins : Vector (F p) nInputs) (k : F p) : Vector (F p) nOutputs :=
  let s0 := mimcSpongeAbsorb c ins k
  Vector.mapFinRange nOutputs fun i => (mimcSpongeState c k s0 i.val).1

end Generic

/-- Raw 256-bit Keccak-256 chain constants for `MiMC7(91)` (seed `"mimc"`),
generated deterministically at elaboration time via `Specs.Keccak256.keccak256Bytes`. -/
def mimc7RawConstants : Vector ℕ 91 :=
  mimc_constants% "mimc" 91

/-- Raw 256-bit Keccak-256 chain constants for `MiMCFeistel(220)` (seed `"mimcsponge"`,
with first and last constants set to `0`), generated deterministically at elaboration time
via `Specs.Keccak256.keccak256Bytes`. -/
def mimcSpongeRawConstants : Vector ℕ 220 :=
  mimc_sponge_constants% "mimcsponge" 220

/-- Standard 91-round `MiMC7` constants reduced modulo `p` (matches circomlib for BN254
and gives the corresponding Keccak-derived constants for BLS12-381). -/
def mimc7Constants (p : ℕ) [Fact p.Prime] : Vector (F p) 91 :=
  mimc7RawConstants.map (fun (x : ℕ) => (x : F p))

/-- Standard 220-round `MiMCSponge` constants reduced modulo `p` (matches circomlib for BN254
and gives the corresponding Keccak-derived constants for BLS12-381). -/
def mimcSpongeConstants (p : ℕ) [Fact p.Prime] : Vector (F p) 220 :=
  mimcSpongeRawConstants.map (fun (x : ℕ) => (x : F p))

/-! ### Regression checks against `iden3/circomlib` reference constants -/

example : mimc7RawConstants[0] = 0 := rfl
example : mimc7RawConstants[1] =
    64665447154620533900971238701180756726397234095608233354611348919746363562215 := rfl
example : mimc7RawConstants[90] =
    101155110717170332238372508094186002147855176782564533193702536504453689483001 := rfl
example : mimcSpongeRawConstants[0] = 0 := rfl
example : mimcSpongeRawConstants[1] =
    7120861356467848435263064379192047478074060781135320967663101236819528304084 := rfl
example : mimcSpongeRawConstants[218] =
    111560756376128810158572842483495179405226765914790376043579900614874964823056 := rfl
example : mimcSpongeRawConstants[219] = 0 := rfl

end Specs.MiMC
