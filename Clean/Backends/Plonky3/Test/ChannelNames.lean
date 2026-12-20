module

import Clean.Backends.Plonky3.Print
import Clean.Utils.Primes
meta import Clean.Backends.Plonky3.Print
meta import Clean.Utils.Primes

open Clean Clean.Air.Flat

namespace Backends.Plonky3.Test.ChannelNames

abbrev Fb := F pBabybear

def single : Channel Fb field where
  name := "same-name"
  Guarantees value _ := value = 7

def pair : Channel Fb fieldPair where
  name := "same-name"
  Guarantees value _ := value = (0, 7)

def aliasChannel : Channel Fb field where
  name := "same-name"
  Guarantees value _ := value = 0

#guard match validateChannelNames [single.toRaw, pair.toRaw] with
  | .error error => toString error == "duplicate channel name 'same-name'"
  | .ok _ => false

#guard match validateChannelNames [single.toRaw, aliasChannel.toRaw] with
  | .error (.duplicateChannelName "same-name") => true
  | _ => false

def sendSeven : GeneralFormalCircuit Fb field unit where
  name := "sender"
  main value := do
    value === 7
    single.push value
  channelsWithRequirements := [single.toRaw]
  ProverAssumptions value _ _ := value = 7
  Spec value _ _ := value = 7
  soundness := by
    circuit_proof_start [single]
    simp_all
  completeness := by
    circuit_proof_start [single]
    exact h_assumptions

def sender : Component Fb where
  circuit := sendSeven
  generation := .preallocated {
    channel := single
    trigger := .pull
    height := 32
    input _ := pure .multiplicity
    rowOf _ := 0
  }

-- Verifier pulls have unit multiplicity, so use 32 copies for the public contribution.
def receiver {Message : TypeMap} [ProvableType Message] (channel : Channel Fb Message)
    (message : Var Message Fb) : Verifier.Program Fb unit where
  main _ := ((), (List.replicate 32 (Verifier.pull channel message).operations).flatten)
  Spec _ _ := True
  soundness _ _ := trivial

-- #459: even a hand-built extraction program cannot combine the sender of [7] with
-- the public receiver of [0, 7], regardless of which channels it declares.
example (program : Program Fb) (component : ComponentProgram Fb)
    (hc : component ∈ program.components)
    (hs : component.interactions = sender.rowOperations.interactions) :
    program.verifierInteractions ≠ (receiver pair (0, 7)).interactions := by
  intro hv
  obtain ⟨channels, unique, tables, verifier⟩ := program.unique_channel_names
  specialize tables component hc
  rw [hs] at tables
  rw [hv] at verifier
  have hsingle : single.toRaw ∈ channels := tables (by simp [sender, sendSeven, circuit_norm])
  have hpair : pair.toRaw ∈ channels := verifier (by simp [receiver, circuit_norm])
  have heq := List.inj_on_of_nodup_map unique hsingle hpair rfl
  have harity := congrArg RawChannel.arity heq
  contradiction

-- Omitting an alias from the declarations cannot hide a different guarantee, even in a
-- generation mode whose channel is lowered to a string.
example (component : Component Fb) (hc : component.circuit.channels = [single.toRaw]) :
    component.generation.channel ≠ aliasChannel.toRaw := by
  intro halias
  have heq := component.generation_channel
  rw [hc, halias, List.mem_singleton] at heq
  have h := congrArg (fun c : RawChannel Fb =>
    c.Guarantees 1 (Vector.replicate c.arity 7) (.empty Fb)) heq
  have hzero : (7 : Fb) = 0 := (h.mpr (fun _ => rfl)) rfl
  exact (by decide : (7 : Fb) ≠ 0) hzero

def repeated : Ensemble Fb unit where
  tables := [sender]
  unique_names := by simp
  channels := [single.toRaw]
  unique_channel_names := by simp
  verifier := receiver single 7
  tables_channels := by simp [sender, sendSeven, circuit_norm]
  verifier_channels := by simp [receiver, circuit_norm]

#guard match lower repeated 100 with
  | .ok program =>
    program.verifierInteractions.length == 32 &&
      program.verifierInteractions.all (·.channel.name == "same-name") &&
      (Print.programToRustFile program).contains "FIXED_HEIGHT: usize = 32"
  | .error _ => false

end Backends.Plonky3.Test.ChannelNames
