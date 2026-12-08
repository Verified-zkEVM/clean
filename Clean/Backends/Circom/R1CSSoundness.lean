/-
Soundness and completeness of the R1CS export.

Relates `compileConstraintsFromPlan` (`R1CS.lean`) and `TopLevelCircuit.toR1CS`
(`TopLevel.lean`) to Clean's circuit semantics (`ConstraintsHoldFlat`,
`TopLevelCircuit.Spec`):

* `compileConstraintsFromPlan_sound`: any witness `w` satisfying the exported R1CS
  (`Sat w cc.constraints`) induces a Clean environment `envOfWitness plan.vm w`
  satisfying `ConstraintsHoldFlat`.
* `compileConstraintsFromPlan_complete`: for any validated `CircuitPlan` built by
  `prepareCircuitPlanFromFlat`, any Clean environment `env` satisfying
  `ConstraintsHoldFlat env plan.flatOps` extends to an R1CS witness `w` with
  `Sat w cc.constraints` agreeing with `env` on every circuit variable.
* `TopLevelCircuit.soundness_r1cs` & `TopLevelCircuit.soundness_r1cs_renumberEquisat`:
  any witness satisfying the compiled R1CS of a `TopLevelCircuit` satisfies
  `top.Spec` assuming only `top.PublicAssumptions` on the public inputs, with
  `.r1cs` signals `1 .. nOutputs` explicitly bound to `top.output` and
  `1 + nOutputs .. nOutputs + nPubInputs` explicitly bound to the public inputs.
-/
module

public import Clean.Backends.Circom.R1CS
public import Clean.Backends.Circom.R1CSSemantics
public import Clean.Backends.Circom.TopLevel
public import Clean.Circuit.Theorems
public import Clean.Circuit.Subcircuit

@[expose] public section

namespace Backends.Circom

open Clean
open Expression (var const add mul)

/-! ## Induced Clean environment and reading typed values from signals -/

/-- The Clean environment induced by an R1CS signal assignment `w`:
circuit variable `v` reads signal `vm.varToSignal[v]` (defaulting to `0` if out of range). -/
def envOfWitness {F : Type} (vm : VarMap) (w : ℕ → F) : Environment F :=
  { get := fun v => w (vm.varToSignal.getD v 0), data := ProverData.empty F }

@[simp] theorem envOfWitness_get {F : Type} (vm : VarMap) (w : ℕ → F) (v : ℕ) :
    (envOfWitness vm w).get v = w (vm.varToSignal.getD v 0) := rfl

theorem envOfWitness_get_of_signalOfVar {F : Type} {vm : VarMap} {w : ℕ → F} {v sig : ℕ}
    (h : signalOfVar vm v = .ok sig) :
    (envOfWitness vm w).get v = w sig := by
  unfold signalOfVar at h
  cases hget : vm.varToSignal[v]? with
  | none => simp [hget] at h
  | some s =>
    simp only [hget, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [envOfWitness_get, Array.getD_eq_getD_getElem?, hget]
    rfl

/-- Read a `ProvableType` value from `size M` consecutive R1CS signals starting at `start`. -/
def readSignals {F : Type} (M : TypeMap) [ProvableType M] (w : ℕ → F) (start : ℕ) : M F :=
  fromElements (Vector.ofFn fun i : Fin (size M) => w (start + i.val))

theorem readSignals_congr {F : Type} (M : TypeMap) [ProvableType M] {w w' : ℕ → F} {start : ℕ}
    (h : ∀ i < size M, w (start + i) = w' (start + i)) :
    readSignals M w start = readSignals M w' start := by
  unfold readSignals
  congr 1
  ext i hi
  simp only [Vector.getElem_ofFn]
  exact h i hi

/-! ## Signal layout invariants (`buildVarToSignal`, `prepareCircuitPlanFromFlat`) -/

section Layout

theorem checkDistinctInRangeAux_ok {label : String} {lo hi : ℕ} :
    ∀ (seen : Array Bool) (xs : List ℕ),
      seen.size = hi - lo →
      checkDistinctInRangeAux label lo hi seen xs = .ok () →
      xs.Nodup ∧ ∀ v ∈ xs, lo ≤ v ∧ v < hi ∧ seen.getD (v - lo) false = false
  | _, [], _, _ => ⟨List.nodup_nil, fun _ h => by simp at h⟩
  | seen, v :: rest, hsize, hok => by
    unfold checkDistinctInRangeAux at hok
    dsimp only at hok
    by_cases hlt : v < lo
    · simp [hlt] at hok
    · simp only [hlt, ↓reduceIte] at hok
      by_cases hge : v ≥ hi
      · simp [hge] at hok
      · simp only [hge, ↓reduceIte] at hok
        by_cases hseen : seen.getD (v - lo) false = true
        · simp [hseen] at hok
        · simp only [hseen] at hok
          have hlo : lo ≤ v := Nat.le_of_not_lt hlt
          have hhi : v < hi := Nat.lt_of_not_le hge
          have hidx : v - lo < seen.size := by omega
          have hseen_false : seen.getD (v - lo) false = false := by
            cases h : seen.getD (v - lo) false
            · rfl
            · exact absurd h hseen
          have hsize' : (seen.setIfInBounds (v - lo) true).size = hi - lo := by
            simp [hsize]
          obtain ⟨hnodup, hrest⟩ := checkDistinctInRangeAux_ok _ rest hsize' hok
          refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
          · intro hv
            obtain ⟨_, _, hfalse⟩ := hrest v hv
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self] at hfalse
            simp [hidx] at hfalse
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact ⟨hlo, hhi, hseen_false⟩
            · obtain ⟨ulo, uhi, ufalse⟩ := hrest u hu'
              have hne : u - lo ≠ v - lo := by
                intro heq
                rw [heq, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self] at ufalse
                simp [hidx] at ufalse
              have u_old : seen.getD (u - lo) false = false := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm hne)] at ufalse
                rwa [Array.getD_eq_getD_getElem?]
              exact ⟨ulo, uhi, u_old⟩

theorem checkDistinctInRange_ok {label : String} {xs : List ℕ} {lo hi : ℕ}
    (h : checkDistinctInRange label xs lo hi = .ok ()) :
    xs.Nodup ∧ ∀ v ∈ xs, lo ≤ v ∧ v < hi := by
  have ⟨hnodup, hall⟩ := checkDistinctInRangeAux_ok (Array.replicate (hi - lo) false) xs
    Array.size_replicate h
  exact ⟨hnodup, fun v hv => ⟨(hall v hv).1, (hall v hv).2.1⟩⟩

theorem resolvePrivateInputs_ok {caller : String} {numInputs numPrvInputs : ℕ}
    {privateInputIdx prvVars : List ℕ}
    (h : resolvePrivateInputs caller numInputs numPrvInputs privateInputIdx = .ok prvVars) :
    prvVars.Nodup ∧ (∀ v ∈ prvVars, v < numInputs) ∧ prvVars.length ≤ numInputs ∧
    (privateInputIdx = [] →
      numPrvInputs ≤ numInputs ∧
      prvVars = (List.range numPrvInputs).map fun i => numInputs - numPrvInputs + i) := by
  unfold resolvePrivateInputs at h
  by_cases hempty : privateInputIdx.isEmpty = true
  · simp only [hempty, ↓reduceIte] at h
    by_cases hgt : numPrvInputs > numInputs
    · simp [hgt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
    · have hle : numPrvInputs ≤ numInputs := Nat.le_of_not_lt hgt
      simp only [hgt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨?_, ?_, ?_, fun _ => ⟨hle, rfl⟩⟩
      · exact List.nodup_range.map (fun _ _ h => by omega)
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        rw [List.mem_range] at hi
        omega
      · simp [hle]
  · have hne : privateInputIdx ≠ [] := fun heq => by simp [heq] at hempty
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hconf : numPrvInputs ≠ 0 ∧ numPrvInputs ≠ privateInputIdx.length
    · simp [hconf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hconf, ↓reduceIte, bind, Except.bind] at h
      cases hchk : checkDistinctInRange s!"{caller}: privateInputIdx" privateInputIdx 0 numInputs with
      | error e => simp [hchk] at h
      | ok u =>
        simp only [hchk, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hnodup, hall⟩ := checkDistinctInRange_ok hchk
        have hlen : privateInputIdx.length ≤ numInputs := by
          have hsub : privateInputIdx ⊆ List.range numInputs := fun v hv =>
            List.mem_range.mpr (hall v hv).2
          calc privateInputIdx.length
            _ ≤ (List.range numInputs).length := hnodup.length_le_of_subset hsub
            _ = numInputs := List.length_range
        exact ⟨hnodup, fun v hv => (hall v hv).2, hlen, fun heq => absurd heq hne⟩

theorem markFlags_size (flags : Array Bool) (vs : List ℕ) :
    (markFlags flags vs).size = flags.size := by
  induction vs generalizing flags with
  | nil => rfl
  | cons v vs ih => simp [markFlags, ih]

theorem markFlags_getD (flags : Array Bool) (vs : List ℕ) (i : ℕ) :
    (markFlags flags vs).getD i false =
      (flags.getD i false || (decide (i < flags.size) && decide (i ∈ vs))) := by
  induction vs generalizing flags with
  | nil => simp [markFlags]
  | cons v vs ih =>
    simp only [markFlags, ih, Array.size_setIfInBounds, List.mem_cons]
    by_cases hi : i < flags.size
    · by_cases heq : i = v
      · subst heq
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self]
        simp [hi]
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm heq),
          ← Array.getD_eq_getD_getElem?]
        simp [hi, heq]
    · simp [Array.getD_eq_getD_getElem?, hi]

theorem fillSignals_size (tbl : Array ℕ) (nextSig : ℕ) (vs : List ℕ) :
    (fillSignals tbl nextSig vs).size = tbl.size := by
  induction vs generalizing tbl nextSig with
  | nil => rfl
  | cons v vs ih => simp [fillSignals, ih]

theorem fillSignals_getElem?_of_not_mem (tbl : Array ℕ) (nextSig : ℕ) (vs : List ℕ)
    {u : ℕ} (hu : u ∉ vs) :
    (fillSignals tbl nextSig vs)[u]? = tbl[u]? := by
  induction vs generalizing tbl nextSig with
  | nil => rfl
  | cons v vs ih =>
    have hne : u ≠ v := fun h => hu (h ▸ List.mem_cons_self ..)
    have hnot : u ∉ vs := fun h => hu (List.mem_cons_of_mem _ h)
    simp only [fillSignals, ih _ _ hnot]
    exact Array.getElem?_setIfInBounds_ne (Ne.symm hne)

theorem fillSignals_getElem?_index (tbl : Array ℕ) (nextSig : ℕ) (vs : List ℕ)
    (hnodup : vs.Nodup) (hbound : ∀ v ∈ vs, v < tbl.size)
    (k : ℕ) (hk : k < vs.length) :
    (fillSignals tbl nextSig vs)[vs[k]]? = some (nextSig + k) := by
  induction vs generalizing tbl nextSig k with
  | nil => simp at hk
  | cons v vs ih =>
    obtain ⟨hvNotMem, hvsNodup⟩ := List.nodup_cons.mp hnodup
    have hvLt : v < tbl.size := hbound v (List.mem_cons_self ..)
    cases k with
    | zero =>
      simp only [fillSignals, List.getElem_cons_zero, Nat.add_zero]
      rw [fillSignals_getElem?_of_not_mem _ _ _ hvNotMem, Array.getElem?_setIfInBounds_self]
      simp [hvLt]
    | succ k' =>
      simp only [fillSignals, List.getElem_cons_succ]
      have hk' : k' < vs.length := by simp at hk; omega
      have hres := ih (tbl.setIfInBounds v nextSig) (nextSig + 1) hvsNodup
        (fun u hu => by simp; exact hbound u (List.mem_cons_of_mem _ hu)) k' hk'
      rw [hres]
      congr 1
      omega

theorem signalOrder_spec {totalVars numInputs : ℕ} {outputVars prvInputVars : List ℕ}
    (hle : numInputs ≤ totalVars)
    (houtNodup : outputVars.Nodup) (houtRange : ∀ v ∈ outputVars, numInputs ≤ v ∧ v < totalVars)
    (hprvNodup : prvInputVars.Nodup) (hprvRange : ∀ v ∈ prvInputVars, v < numInputs) :
    let order := signalOrder totalVars numInputs outputVars prvInputVars
    order.Nodup ∧ (∀ v, v ∈ order ↔ v < totalVars) ∧ order.length = totalVars := by
  dsimp only [signalOrder]
  set isPrv := markFlags (Array.replicate numInputs false) prvInputVars
  set pubInputVars := (List.range numInputs).filter fun v => !isPrv.getD v false
  set isOut := markFlags (Array.replicate totalVars false) outputVars
  set otherWitnessVars :=
    (List.range (totalVars - numInputs)).map (numInputs + ·) |>.filter fun v => !isOut.getD v false
  have hisPrv : ∀ v < numInputs, isPrv.getD v false = decide (v ∈ prvInputVars) := by
    intro v hv
    rw [show isPrv = markFlags (Array.replicate numInputs false) prvInputVars from rfl, markFlags_getD]
    simp [Array.getD_eq_getD_getElem?, hv]
  have hisOut : ∀ v < totalVars, isOut.getD v false = decide (v ∈ outputVars) := by
    intro v hv
    rw [show isOut = markFlags (Array.replicate totalVars false) outputVars from rfl, markFlags_getD]
    simp [Array.getD_eq_getD_getElem?, hv]
  have hpubMem : ∀ v, v ∈ pubInputVars ↔ v < numInputs ∧ v ∉ prvInputVars := by
    intro v
    simp only [pubInputVars, List.mem_filter, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨hv, hnot⟩
      rw [hisPrv v hv] at hnot
      exact ⟨hv, by simpa using hnot⟩
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      rw [hisPrv v hv]
      simpa using hnot
  have hothMem : ∀ v, v ∈ otherWitnessVars ↔ numInputs ≤ v ∧ v < totalVars ∧ v ∉ outputVars := by
    intro v
    simp only [otherWitnessVars, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hnot⟩
      have hlt : numInputs + i < totalVars := by omega
      rw [hisOut _ hlt] at hnot
      exact ⟨Nat.le_add_right _ _, hlt, by simpa using hnot⟩
    · rintro ⟨hge, hlt, hnot⟩
      refine ⟨⟨v - numInputs, by omega, by omega⟩, ?_⟩
      rw [hisOut _ hlt]
      simpa using hnot
  have hpubNodup : pubInputVars.Nodup := List.nodup_range.filter _
  have hothNodup : otherWitnessVars.Nodup :=
    (List.nodup_range.map (fun _ _ h => by omega)).filter _
  have hnodup : (outputVars ++ pubInputVars ++ prvInputVars ++ otherWitnessVars).Nodup := by
    simp only [List.nodup_append]
    refine ⟨⟨⟨houtNodup, hpubNodup, ?_⟩, hprvNodup, ?_⟩, hothNodup, ?_⟩
    · intro a ha b hb heq; subst heq
      have := (houtRange a ha).1
      have := (hpubMem a).mp hb
      omega
    · intro a ha b hb heq; subst heq
      rcases List.mem_append.mp ha with ha | ha
      · have := (houtRange a ha).1; have := hprvRange a hb; omega
      · exact ((hpubMem a).mp ha).2 hb
    · intro a ha b hb heq; subst heq
      obtain ⟨hge, _, hnotOut⟩ := (hothMem a).mp hb
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact hnotOut ha
        · have := ((hpubMem a).mp ha).1; omega
      · have := hprvRange a ha; omega
  have hmem : ∀ v, v ∈ outputVars ++ pubInputVars ++ prvInputVars ++ otherWitnessVars ↔ v < totalVars := by
    intro v
    simp only [List.mem_append, hpubMem, hothMem]
    constructor
    · intro h
      rcases h with ((h | h) | h) | h
      · exact (houtRange v h).2
      · omega
      · have := hprvRange v h; omega
      · exact h.2.1
    · intro hv
      by_cases hlt : v < numInputs
      · by_cases hprv : v ∈ prvInputVars
        · exact .inl (.inr hprv)
        · exact .inl (.inl (.inr ⟨hlt, hprv⟩))
      · by_cases hout : v ∈ outputVars
        · exact .inl (.inl (.inl hout))
        · exact .inr ⟨Nat.le_of_not_lt hlt, hv, hout⟩
  have hlen : (outputVars ++ pubInputVars ++ prvInputVars ++ otherWitnessVars).length = totalVars := by
    apply Nat.le_antisymm
    · calc (outputVars ++ pubInputVars ++ prvInputVars ++ otherWitnessVars).length
        _ ≤ (List.range totalVars).length :=
          hnodup.length_le_of_subset fun v hv => List.mem_range.mpr ((hmem v).mp hv)
        _ = totalVars := List.length_range
    · calc totalVars
        _ = (List.range totalVars).length := List.length_range.symm
        _ ≤ (outputVars ++ pubInputVars ++ prvInputVars ++ otherWitnessVars).length :=
          List.nodup_range.length_le_of_subset fun v hv => (hmem v).mpr (List.mem_range.mp hv)
  exact ⟨hnodup, hmem, hlen⟩

end Layout

/-! ## Generic field soundness and completeness -/

section Generic

variable {F : Type} [FiniteField F]

/-- Well-formedness properties of a `CircuitPlan` produced by `prepareCircuitPlanFromFlat`. -/
structure ValidPlan (plan : CircuitPlan F) : Prop where
  prime_eq : plan.vm.prime = FiniteField.size F
  size_eq : plan.vm.varToSignal.size = plan.vm.numInputs + plan.witnessCount
  sig_bounds : ∀ v sig, signalOfVar plan.vm v = .ok sig →
    1 ≤ sig ∧ sig ≤ plan.vm.numInputs + plan.witnessCount
  sig_inj : ∀ v₁ v₂ sig, signalOfVar plan.vm v₁ = .ok sig →
    signalOfVar plan.vm v₂ = .ok sig → v₁ = v₂
  output_sig : ∀ (k : ℕ) (hk : k < plan.vm.outputVars.length),
    signalOfVar plan.vm plan.vm.outputVars[k] = .ok (1 + k)
  numOutputs_eq : plan.vm.numOutputs = plan.vm.outputVars.length
  numInputs_split : plan.numPubInputs + plan.numPrvInputs = plan.vm.numInputs

theorem prepareCircuitPlanFromFlat_valid {caller : String} {fieldPrime numInputs : ℕ}
    {inputNames : List String} {outputVarIdx : List ℕ}
    {flatOps : List (FlatOperation F)} {numWords numPrvInputs : ℕ}
    {privateInputIdx : List ℕ} {plan : CircuitPlan F}
    (h : prepareCircuitPlanFromFlat caller fieldPrime numInputs inputNames outputVarIdx
      flatOps numWords numPrvInputs privateInputIdx = .ok plan) :
    ValidPlan plan ∧
    plan.flatOps = flatOps ∧
    plan.vm.numInputs = numInputs ∧
    plan.vm.outputVars = outputVarIdx ∧
    plan.numPrvInputs = plan.prvInputVars.length ∧
    (privateInputIdx = [] →
      plan.numPrvInputs = numPrvInputs ∧
      plan.numPubInputs = numInputs - numPrvInputs ∧
      ∀ j < numInputs, signalOfVar plan.vm j = .ok (1 + outputVarIdx.length + j)) := by
  unfold prepareCircuitPlanFromFlat at h
  dsimp only at h
  by_cases h1 : fieldPrime < 2
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [h1, ↓reduceIte] at h
  by_cases hPrime : FiniteField.size F ≠ fieldPrime
  · simp [hPrime, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hPrime, ↓reduceIte] at h
  have hPrimeEq : fieldPrime = FiniteField.size F := by
    by_contra hne; exact hPrime hne.symm
  by_cases h2 : numWords = 1 ∧ fieldPrime > singleWordPrimeMax
  · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : numWords * limbBits < Nat.log2 fieldPrime + 1
  · simp [h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : numWords > 1 ∧ fieldPrime % 2 = 0
  · simp [h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [h4, ↓reduceIte] at h
  by_cases h6 : (!inputNames.isEmpty) = true ∧ inputNames.length ≠ numInputs
  · simp [h6, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : (!inputNames.isEmpty) = true ∧ hasDuplicateStrings inputNames = true
  · simp [h7, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [h7, ↓reduceIte, bind, Except.bind] at h
  cases hprv : resolvePrivateInputs caller numInputs numPrvInputs privateInputIdx with
  | error e => simp [hprv] at h
  | ok prvVars =>
    simp only [hprv] at h
    cases hfold : scanWitnessStats flatOps with
    | mk witnessTotal p2 =>
      rcases p2 with ⟨maxSteps, hasNative⟩
      rw [hfold] at h
      dsimp only at h
      set totalVars := numInputs + witnessTotal
      cases hasNative with
      | true => simp [throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hchk : checkDistinctInRange s!"{caller}: outputVarIdx" outputVarIdx numInputs totalVars with
      | error e => simp [hchk] at h
      | ok u =>
        simp only [hchk, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hprvNodup, hprvRange, hprvLen, hprvEmpty⟩ := resolvePrivateInputs_ok hprv
        obtain ⟨houtNodup, houtRange⟩ := checkDistinctInRange_ok hchk
        have hle : numInputs ≤ totalVars := Nat.le_add_right _ _
        obtain ⟨hordNodup, hordMem, hordLen⟩ :=
          signalOrder_spec hle houtNodup houtRange hprvNodup hprvRange
        set order := signalOrder totalVars numInputs outputVarIdx prvVars
        have hordBound : ∀ v ∈ order, v < (Array.replicate totalVars 0).size := fun v hv => by
          simpa using (hordMem v).mp hv
        have htblSize : (buildVarToSignal totalVars numInputs outputVarIdx prvVars).size = totalVars := by
          simp [buildVarToSignal, fillSignals_size]
        have hgetIdx : ∀ (k : ℕ) (hk : k < order.length),
            (buildVarToSignal totalVars numInputs outputVarIdx prvVars)[order[k]]? = some (1 + k) :=
          fun k hk => fillSignals_getElem?_index _ 1 order hordNodup hordBound k hk
        have hsig_of_var : ∀ v sig,
            (buildVarToSignal totalVars numInputs outputVarIdx prvVars)[v]? = some sig →
            ∃ (k : ℕ) (hk : k < order.length), order[k] = v ∧ sig = 1 + k := by
          intro v sig hv
          have hvlt : v < totalVars := by
            have := (Array.getElem?_eq_some_iff.mp hv).1
            rwa [htblSize] at this
          have hvMem : v ∈ order := (hordMem v).mpr hvlt
          obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hvMem
          have hsome := hgetIdx k hk
          rw [heq, hv] at hsome
          exact ⟨k, hk, heq, Option.some.inj hsome⟩
        refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
        · refine ⟨hPrimeEq, htblSize, ?_, ?_, ?_, rfl, ?_⟩
          · intro v sig hv
            unfold signalOfVar at hv
            cases hget : (buildVarToSignal totalVars numInputs outputVarIdx prvVars)[v]? with
            | none => simp [hget] at hv
            | some s =>
              simp only [hget, pure, Except.pure, Except.ok.injEq] at hv
              subst hv
              obtain ⟨k, hk, _, rfl⟩ := hsig_of_var v s hget
              have hk' : k < totalVars := hordLen ▸ hk
              dsimp only [totalVars] at hk'
              dsimp only
              omega
          · intro v₁ v₂ sig h1 h2
            unfold signalOfVar at h1 h2
            cases hg1 : (buildVarToSignal totalVars numInputs outputVarIdx prvVars)[v₁]? with
            | none => simp [hg1] at h1
            | some s1 =>
              cases hg2 : (buildVarToSignal totalVars numInputs outputVarIdx prvVars)[v₂]? with
              | none => simp [hg2] at h2
              | some s2 =>
                simp only [hg1, pure, Except.pure, Except.ok.injEq] at h1
                simp only [hg2, pure, Except.pure, Except.ok.injEq] at h2
                subst h1; subst h2
                obtain ⟨k1, hk1, heq1, hs1⟩ := hsig_of_var v₁ _ hg1
                obtain ⟨k2, hk2, heq2, hs2⟩ := hsig_of_var v₂ _ hg2
                have hk : k1 = k2 := by omega
                subst hk
                rw [← heq1, ← heq2]
          · intro k hk
            dsimp only at hk
            have hkOrd : k < order.length := by
              dsimp only [order, signalOrder]
              simp only [List.length_append]
              omega
            have hOrdK : order[k] = outputVarIdx[k] := by
              dsimp only [order, signalOrder]
              simp only [List.append_assoc]
              exact List.getElem_append_left hk
            have hsome := hgetIdx k hkOrd
            rw [hOrdK] at hsome
            simp [signalOfVar, hsome, pure, Except.pure]
          · dsimp only
            omega
        · intro hempty
          obtain ⟨hPrvLe, hPrvEq⟩ := hprvEmpty hempty
          have hPrvLenEq : prvVars.length = numPrvInputs := by simp [hPrvEq]
          refine ⟨hPrvLenEq, by dsimp only; omega, ?_⟩
          intro j hj
          set isPrv := markFlags (Array.replicate numInputs false) prvVars
          set pubInputVars := (List.range numInputs).filter fun v => !isPrv.getD v false
          have hpubEq : pubInputVars = List.range (numInputs - numPrvInputs) := by
            have hfil : ∀ v < numInputs, (!isPrv.getD v false) = decide (v < numInputs - numPrvInputs) := by
              intro v hv
              rw [show isPrv = markFlags (Array.replicate numInputs false) prvVars from rfl,
                markFlags_getD]
              simp only [Array.getD_eq_getD_getElem?, Array.size_replicate, Array.getElem?_replicate,
                hv, ↓reduceIte, Option.getD_some, Bool.false_or, decide_true, Bool.true_and, hPrvEq,
                List.mem_map, List.mem_range]
              by_cases hlt : v < numInputs - numPrvInputs
              · have hnot : ¬ ∃ i < numPrvInputs, numInputs - numPrvInputs + i = v := by
                  rintro ⟨i, _, hi⟩; omega
                simp [hlt, hnot]
              · have hex : ∃ i < numPrvInputs, numInputs - numPrvInputs + i = v :=
                  ⟨v - (numInputs - numPrvInputs), by omega, by omega⟩
                simp [hlt, hex]
            have hrange : List.range numInputs =
                List.range (numInputs - numPrvInputs) ++
                (List.range numPrvInputs).map (fun i => numInputs - numPrvInputs + i) := by
              have hsplit : numInputs = (numInputs - numPrvInputs) + numPrvInputs := by omega
              conv_lhs => rw [hsplit, List.range_add]
            rw [show pubInputVars = (List.range numInputs).filter (fun v => !isPrv.getD v false) from rfl,
              hrange, List.filter_append]
            have h1' : (List.range (numInputs - numPrvInputs)).filter (fun v => !isPrv.getD v false) =
                List.range (numInputs - numPrvInputs) := by
              rw [List.filter_eq_self]
              intro v hv
              rw [List.mem_range] at hv
              rw [hfil v (by omega)]
              simp [hv]
            have h2' : ((List.range numPrvInputs).map fun i => numInputs - numPrvInputs + i).filter
                (fun v => !isPrv.getD v false) = [] := by
              rw [List.filter_eq_nil_iff]
              intro v hv
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
              rw [List.mem_range] at hi
              rw [hfil _ (by omega)]
              simp
            rw [h1', h2', List.append_nil]
          have hpubPrv : pubInputVars ++ prvVars = List.range numInputs := by
            rw [hpubEq, hPrvEq]
            have hsplit : numInputs = (numInputs - numPrvInputs) + numPrvInputs := by omega
            conv_rhs => rw [hsplit, List.range_add]
          have hordEq : order = outputVarIdx ++ (List.range numInputs) ++
              ((List.range (totalVars - numInputs)).map (numInputs + ·) |>.filter
                fun v => !(markFlags (Array.replicate totalVars false) outputVarIdx).getD v false) := by
            dsimp only [order, signalOrder]
            rw [List.append_assoc outputVarIdx, hpubPrv]
          have hidxLt : outputVarIdx.length + j < order.length := by
            rw [hordEq]
            simp only [List.length_append, List.length_range]
            omega
          have hOrdAt : order[outputVarIdx.length + j] = j := by
            simp only [hordEq]
            have hlt1 : outputVarIdx.length + j < (outputVarIdx ++ List.range numInputs).length := by
              simp [hj]
            rw [List.getElem_append_left hlt1, List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have hsome := hgetIdx (outputVarIdx.length + j) hidxLt
          rw [hOrdAt] at hsome
          simp only [signalOfVar, hsome, pure, Except.pure, Except.ok.injEq]
          omega

/-! ## Flattening equations, monotonicity, and soundness -/

omit [FiniteField F] in
theorem isConstant_eq_true {lc : List (ℕ × F)} (h : isConstant lc = true) : ∃ c, lc = [(0, c)] := by
  match lc, h with
  | [(0, c)], _ => exact ⟨c, rfl⟩
  | [], h => simp [isConstant] at h
  | [(n + 1, _)], h => simp [isConstant] at h
  | _ :: _ :: _, h => simp [isConstant] at h

theorem flattenExpr_constraints_mono (vm : VarMap) :
    ∀ (e : Expression F) (st st' : FlattenState F) (lc : List (ℕ × F)),
      flattenExpr vm e st = .ok (lc, st') →
      st.nextSignal ≤ st'.nextSignal ∧ ∀ c ∈ st.constraints, c ∈ st'.constraints
  | var i, st, st', lc, h => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hs : signalOfVar vm i.index with
    | error e => simp [hs] at h
    | ok sig =>
      simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨Nat.le_refl _, fun _ hc => hc⟩
  | Expression.const _, st, st', lc, h => by
    simp only [flattenExpr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ hc => hc⟩
  | add a b, st, st', lc, h => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : flattenExpr vm a st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨la, st1⟩ := ra
      simp only [ha] at h
      cases hb : flattenExpr vm b st1 with
      | error e => simp [hb] at h
      | ok rb =>
        obtain ⟨lb, st2⟩ := rb
        simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have h1 := flattenExpr_constraints_mono vm a st st1 la ha
        have h2 := flattenExpr_constraints_mono vm b st1 st2 lb hb
        exact ⟨Nat.le_trans h1.1 h2.1, fun c hc => h2.2 c (h1.2 c hc)⟩
  | mul a b, st, st', lc, h => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : flattenExpr vm a st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨la, st1⟩ := ra
      simp only [ha] at h
      cases hb : flattenExpr vm b st1 with
      | error e => simp [hb] at h
      | ok rb =>
        obtain ⟨lb, st2⟩ := rb
        simp only [hb] at h
        have h1 := flattenExpr_constraints_mono vm a st st1 la ha
        have h2 := flattenExpr_constraints_mono vm b st1 st2 lb hb
        split_ifs at h with hca hcb
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨Nat.le_trans h1.1 h2.1, fun c hc => h2.2 c (h1.2 c hc)⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨Nat.le_trans h1.1 h2.1, fun c hc => h2.2 c (h1.2 c hc)⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact ⟨Nat.le_trans (Nat.le_trans h1.1 h2.1) (Nat.le_succ _),
            fun c hc => List.mem_cons_of_mem _ (h2.2 c (h1.2 c hc))⟩

/-- If the constraints produced while flattening `e` hold under `w`, the resulting linear
combination evaluates to `e` under `envOfWitness vm w`. -/
theorem flattenExpr_eval (vm : VarMap) {w : ℕ → F} (h0 : w 0 = 1) :
    ∀ (e : Expression F) (st st' : FlattenState F) (lc : List (ℕ × F)),
      flattenExpr vm e st = .ok (lc, st') →
      (∀ c ∈ st'.constraints, Constraint.Holds w c) →
      evalLC w lc = Expression.eval (envOfWitness vm w) e
  | var i, st, st', lc, h, _ => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hs : signalOfVar vm i.index with
    | error e => simp [hs] at h
    | ok sig =>
      simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rw [evalLC_cons, evalLC_nil, one_mul, add_zero]
      exact (envOfWitness_get_of_signalOfVar hs).symm
  | Expression.const k, st, st', lc, h, _ => by
    simp only [flattenExpr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp [Expression.eval, h0]
  | add a b, st, st', lc, h, hh => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : flattenExpr vm a st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨la, st1⟩ := ra
      simp only [ha] at h
      cases hb : flattenExpr vm b st1 with
      | error e => simp [hb] at h
      | ok rb =>
        obtain ⟨lb, st2⟩ := rb
        simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hmono := (flattenExpr_constraints_mono vm b st1 st2 lb hb).2
        have eva := flattenExpr_eval vm h0 a st st1 la ha (fun c hc => hh c (hmono c hc))
        have evb := flattenExpr_eval vm h0 b st1 st2 lb hb hh
        rw [evalLC_addLinCombs, eva, evb]
        rfl
  | mul a b, st, st', lc, h, hh => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : flattenExpr vm a st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨la, st1⟩ := ra
      simp only [ha] at h
      cases hb : flattenExpr vm b st1 with
      | error e => simp [hb] at h
      | ok rb =>
        obtain ⟨lb, st2⟩ := rb
        simp only [hb] at h
        have hmono := (flattenExpr_constraints_mono vm b st1 st2 lb hb).2
        split_ifs at h with hca hcb
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have eva := flattenExpr_eval vm h0 a st st1 la ha (fun c hc => hh c (hmono c hc))
          have evb := flattenExpr_eval vm h0 b st1 st2 lb hb hh
          obtain ⟨k, rfl⟩ := isConstant_eq_true hca
          rw [evalLC_scaleLinComb, evb]
          simp only [evalLC_cons, evalLC_nil, h0, mul_one, add_zero] at eva
          simp [Expression.eval, ← eva]
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have eva := flattenExpr_eval vm h0 a st st1 la ha (fun c hc => hh c (hmono c hc))
          have evb := flattenExpr_eval vm h0 b st1 st2 lb hb hh
          obtain ⟨k, rfl⟩ := isConstant_eq_true hcb
          rw [evalLC_scaleLinComb, eva]
          simp only [evalLC_cons, evalLC_nil, h0, mul_one, add_zero] at evb
          simp [Expression.eval, ← evb, mul_comm]
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hrow := hh _ (List.mem_cons_self ..)
          have hrest : ∀ c ∈ st2.constraints, Constraint.Holds w c :=
            fun c hc => hh c (List.mem_cons_of_mem _ hc)
          have eva := flattenExpr_eval vm h0 a st st1 la ha (fun c hc => hrest c (hmono c hc))
          have evb := flattenExpr_eval vm h0 b st1 st2 lb hb hrest
          simp only [Constraint.Holds, evalLC_cons, evalLC_nil, one_mul, add_zero] at hrow
          simp only [evalLC_cons, evalLC_nil, one_mul, add_zero, Expression.eval]
          rw [← hrow, eva, evb]

theorem processOps_ok_mono (vm : VarMap) :
    ∀ (ops : List (FlatOperation F)) (st : FlattenState F) (cs : List (Constraint F)) (n : ℕ),
      processOps vm ops st = .ok (cs, n) →
      ∀ c ∈ st.constraints, c ∈ cs
  | [], st, cs, n, h, c, hc => by
    simp only [processOps, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact hc
  | .witness _ _ :: rest, st, cs, n, h, c, hc =>
    processOps_ok_mono vm rest st cs n h c hc
  | .assert e :: rest, st, cs, n, h, c, hc => by
    unfold processOps lowerAssert at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hf : flattenExpr vm e st with
    | error err => simp [hf] at h
    | ok r =>
      obtain ⟨lc, st1⟩ := r
      simp only [hf] at h
      exact processOps_ok_mono vm rest _ cs n h c
        (List.mem_cons_of_mem _ ((flattenExpr_constraints_mono vm e st st1 lc hf).2 c hc))
  | .lookup _ :: _, _, _, _, h, _, _ => by simp [processOps] at h
  | .interact _ :: _, _, _, _, h, _, _ => by simp [processOps] at h

theorem processOps_sound (vm : VarMap) {w : ℕ → F} (h0 : w 0 = 1) :
    ∀ (ops : List (FlatOperation F)) (st : FlattenState F) (cs : List (Constraint F)) (n : ℕ),
      processOps vm ops st = .ok (cs, n) →
      (∀ c ∈ cs, Constraint.Holds w c) →
      (∀ e ∈ FlatOperation.constraints ops, Expression.eval (envOfWitness vm w) e = 0) ∧
      FlatOperation.lookups ops = [] ∧ FlatOperation.interactions ops = []
  | [], _, _, _, _, _ => ⟨fun e he => by simp [FlatOperation.constraints] at he, rfl, rfl⟩
  | .witness _ _ :: rest, st, cs, n, h, hh => by
    have ih := processOps_sound vm h0 rest st cs n h hh
    simp only [FlatOperation.constraints, FlatOperation.lookups, FlatOperation.interactions]
    exact ih
  | .assert e :: rest, st, cs, n, h, hh => by
    unfold processOps lowerAssert at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hf : flattenExpr vm e st with
    | error err => simp [hf] at h
    | ok r =>
      obtain ⟨lc, st1⟩ := r
      simp only [hf] at h
      have ih := processOps_sound vm h0 rest _ cs n h hh
      refine ⟨fun e' he' => ?_, ?_, ?_⟩
      · simp only [FlatOperation.constraints, List.mem_cons] at he'
        rcases he' with rfl | he'
        · have hrow : Constraint.Holds w (lc, [(0, (1 : F))], []) :=
            hh _ (processOps_ok_mono vm rest _ cs n h _ (List.mem_cons_self ..))
          have hsub : ∀ c ∈ st1.constraints, Constraint.Holds w c :=
            fun c hc => hh c (processOps_ok_mono vm rest _ cs n h c (List.mem_cons_of_mem _ hc))
          rw [← flattenExpr_eval vm h0 e' st st1 lc hf hsub]
          simp only [Constraint.Holds, evalLC_cons, evalLC_nil, h0, mul_one, add_zero] at hrow
          exact hrow
        · exact ih.1 e' he'
      · simp only [FlatOperation.lookups]
        exact ih.2.1
      · simp only [FlatOperation.interactions]
        exact ih.2.2
  | .lookup _ :: _, _, _, _, h, _ => by simp [processOps] at h
  | .interact _ :: _, _, _, _, h, _ => by simp [processOps] at h

/-- **Soundness of `compileConstraintsFromPlan`.** Any witness satisfying the compiled
R1CS constraints satisfies `ConstraintsHoldFlat` under the induced Clean environment
(and the operations contain no interactions). -/
theorem compileConstraintsFromPlan_sound {plan : CircuitPlan F} {cc : CompiledConstraints F}
    (h : compileConstraintsFromPlan plan = .ok cc)
    {w : ℕ → F} (hw : Sat w cc.constraints) :
    ConstraintsHoldFlat (envOfWitness plan.vm w) plan.flatOps ∧
    FlatOperation.interactions plan.flatOps = [] := by
  unfold compileConstraintsFromPlan at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hp : processOps plan.vm plan.flatOps { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } with
  | error e => simp [hp] at h
  | ok r =>
    obtain ⟨allCs, nVars⟩ := r
    simp only [hp, Except.ok.injEq] at h
    subst h
    obtain ⟨hc, hl, hi⟩ := processOps_sound plan.vm hw.1 plan.flatOps _ allCs nVars hp
      (fun c hc => hw.2 c (List.mem_reverse.mpr hc))
    refine ⟨?_, hi⟩
    rw [FlatOperation.constraintsHoldFlat_iff_forall_mem]
    exact ⟨hc, by rw [hl]; simp⟩

/-! ## Export completeness (`compileConstraintsFromPlan_complete`) -/

/-- Every signal index appearing in `lc` is strictly below `bound`. -/
def LCBelow (bound : ℕ) (lc : List (ℕ × F)) : Prop :=
  ∀ i c, (i, c) ∈ lc → i < bound

/-- Every signal index appearing in constraint `(a, b, c)` is strictly below `bound`. -/
def ConstraintBelow (bound : ℕ) : Constraint F → Prop
  | (a, b, c) => LCBelow bound a ∧ LCBelow bound b ∧ LCBelow bound c

omit [FiniteField F] in
theorem lcBelow_mono {m n : ℕ} (hmn : m ≤ n) {lc : List (ℕ × F)} (h : LCBelow m lc) :
    LCBelow n lc := fun i c hic => Nat.lt_of_lt_of_le (h i c hic) hmn

omit [FiniteField F] in
theorem constraintBelow_mono {m n : ℕ} (hmn : m ≤ n) {con : Constraint F}
    (h : ConstraintBelow m con) : ConstraintBelow n con := by
  rcases con with ⟨a, b, c⟩
  exact ⟨lcBelow_mono hmn h.1, lcBelow_mono hmn h.2.1, lcBelow_mono hmn h.2.2⟩

theorem lcBelow_scaleLinComb {bound : ℕ} {k : F} {lc : List (ℕ × F)} (h : LCBelow bound lc) :
    LCBelow bound (scaleLinComb k lc) := by
  intro i c hic
  obtain ⟨c', hc'⟩ := mem_scaleLinComb hic
  exact h i c' hc'

theorem lcBelow_addLinCombs {bound : ℕ} {a b : List (ℕ × F)}
    (ha : LCBelow bound a) (hb : LCBelow bound b) : LCBelow bound (addLinCombs a b) := by
  intro i c hic
  rcases mem_addLinCombs hic with ⟨c', hc'⟩ | ⟨c', hc'⟩
  · exact ha i c' hc'
  · exact hb i c' hc'

theorem evalLC_congr_below {bound : ℕ} {w w' : ℕ → F} {lc : List (ℕ × F)}
    (hb : LCBelow bound lc) (h : ∀ i < bound, w i = w' i) :
    evalLC w lc = evalLC w' lc :=
  evalLC_congr fun i c hic => h i (hb i c hic)

theorem holds_congr_below {bound : ℕ} {w w' : ℕ → F} {con : Constraint F}
    (hb : ConstraintBelow bound con) (h : ∀ i < bound, w i = w' i) :
    Constraint.Holds w con ↔ Constraint.Holds w' con := by
  rcases con with ⟨a, b, c⟩
  simp only [Constraint.Holds, evalLC_congr_below hb.1 h, evalLC_congr_below hb.2.1 h,
    evalLC_congr_below hb.2.2 h]

theorem flattenExpr_complete (vm : VarMap) (env : Environment F) (base : ℕ)
    (hbase : 1 ≤ base)
    (hsigLt : ∀ v sig, signalOfVar vm v = .ok sig → sig < base) :
    ∀ (e : Expression F) (st st' : FlattenState F) (lc : List (ℕ × F)),
      flattenExpr vm e st = .ok (lc, st') →
      base ≤ st.nextSignal →
      (∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c) →
      ∀ (w : ℕ → F),
        w 0 = 1 →
        (∀ v sig, signalOfVar vm v = .ok sig → w sig = env.get v) →
        (∀ c ∈ st.constraints, Constraint.Holds w c) →
        LCBelow st'.nextSignal lc ∧
        (∀ c ∈ st'.constraints, ConstraintBelow st'.nextSignal c) ∧
        ∃ w' : ℕ → F,
          (∀ i < st.nextSignal, w' i = w i) ∧
          (∀ c ∈ st'.constraints, Constraint.Holds w' c) ∧
          evalLC w' lc = Expression.eval env e
  | var i, st, st', lc, h, hbaseSt, hcb, w, _, hvar, hhold => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hs : signalOfVar vm i.index with
    | error err => simp [hs] at h
    | ok sig =>
      simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, hcb, w, fun _ _ => rfl, hhold, ?_⟩
      · intro j c hj
        simp only [List.mem_singleton, Prod.ext_iff] at hj
        obtain ⟨rfl, _⟩ := hj
        exact Nat.lt_of_lt_of_le (hsigLt i.index j hs) hbaseSt
      · simp [Expression.eval, hvar i.index sig hs]
  | Expression.const k, st, st', lc, h, hbaseSt, hcb, w, h0, _, hhold => by
    simp only [flattenExpr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, hcb, w, fun _ _ => rfl, hhold, ?_⟩
    · intro j c hj
      simp only [List.mem_singleton, Prod.ext_iff] at hj
      obtain ⟨rfl, _⟩ := hj
      omega
    · simp [Expression.eval, h0]
  | add a b, st, st', lc, h, hbaseSt, hcb, w, h0, hvar, hhold => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : flattenExpr vm a st with
    | error err => simp [ha] at h
    | ok ra =>
      obtain ⟨la, st1⟩ := ra
      simp only [ha] at h
      cases hb : flattenExpr vm b st1 with
      | error err => simp [hb] at h
      | ok rb =>
        obtain ⟨lb, st2⟩ := rb
        simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hmonoA := (flattenExpr_constraints_mono vm a st st1 la ha).1
        have hmonoB := (flattenExpr_constraints_mono vm b st1 st2 lb hb).1
        obtain ⟨hba, hcba, w1, hag1, hh1, eva⟩ :=
          flattenExpr_complete vm env base hbase hsigLt a st st1 la ha hbaseSt hcb w h0 hvar hhold
        have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
        have hvar1 : ∀ v sig, signalOfVar vm v = .ok sig → w1 sig = env.get v := fun v sig hs =>
          (hag1 sig (Nat.lt_of_lt_of_le (hsigLt v sig hs) hbaseSt)).trans (hvar v sig hs)
        obtain ⟨hbb, hcbb, w2, hag2, hh2, evb⟩ :=
          flattenExpr_complete vm env base hbase hsigLt b st1 st2 lb hb (Nat.le_trans hbaseSt hmonoA) hcba w1 h0_1 hvar1 hh1
        refine ⟨lcBelow_addLinCombs (lcBelow_mono hmonoB hba) hbb, hcbb, w2, ?_, hh2, ?_⟩
        · intro i hi
          exact (hag2 i (Nat.lt_of_lt_of_le hi hmonoA)).trans (hag1 i hi)
        · rw [evalLC_addLinCombs, evalLC_congr_below hba hag2, eva, evb]
          rfl
  | mul a b, st, st', lc, h, hbaseSt, hcb, w, h0, hvar, hhold => by
    unfold flattenExpr at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : flattenExpr vm a st with
    | error err => simp [ha] at h
    | ok ra =>
      obtain ⟨la, st1⟩ := ra
      simp only [ha] at h
      cases hb : flattenExpr vm b st1 with
      | error err => simp [hb] at h
      | ok rb =>
        obtain ⟨lb, st2⟩ := rb
        simp only [hb] at h
        have hmonoA := (flattenExpr_constraints_mono vm a st st1 la ha).1
        have hmonoB := (flattenExpr_constraints_mono vm b st1 st2 lb hb).1
        obtain ⟨hba, hcba, w1, hag1, hh1, eva⟩ :=
          flattenExpr_complete vm env base hbase hsigLt a st st1 la ha hbaseSt hcb w h0 hvar hhold
        have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
        have hvar1 : ∀ v sig, signalOfVar vm v = .ok sig → w1 sig = env.get v := fun v sig hs =>
          (hag1 sig (Nat.lt_of_lt_of_le (hsigLt v sig hs) hbaseSt)).trans (hvar v sig hs)
        obtain ⟨hbb, hcbb, w2, hag2, hh2, evb⟩ :=
          flattenExpr_complete vm env base hbase hsigLt b st1 st2 lb hb (Nat.le_trans hbaseSt hmonoA) hcba w1 h0_1 hvar1 hh1
        have h0_2 : w2 0 = 1 := (hag2 0 (by omega)).trans h0_1
        have eva2 : evalLC w2 la = Expression.eval env a :=
          (evalLC_congr_below hba hag2).trans eva
        have hba2 : LCBelow st2.nextSignal la := lcBelow_mono hmonoB hba
        split_ifs at h with hca hcb'
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨k, rfl⟩ := isConstant_eq_true hca
          refine ⟨lcBelow_scaleLinComb hbb, hcbb, w2, ?_, hh2, ?_⟩
          · intro i hi; exact (hag2 i (Nat.lt_of_lt_of_le hi hmonoA)).trans (hag1 i hi)
          · rw [evalLC_scaleLinComb, evb]
            simp only [evalLC_cons, evalLC_nil, h0_2, mul_one, add_zero] at eva2
            simp [Expression.eval, ← eva2]
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨k, rfl⟩ := isConstant_eq_true hcb'
          refine ⟨lcBelow_scaleLinComb hba2, hcbb, w2, ?_, hh2, ?_⟩
          · intro i hi; exact (hag2 i (Nat.lt_of_lt_of_le hi hmonoA)).trans (hag1 i hi)
          · rw [evalLC_scaleLinComb, eva2]
            simp only [evalLC_cons, evalLC_nil, h0_2, mul_one, add_zero] at evb
            simp [Expression.eval, ← evb, mul_comm]
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          set k := st2.nextSignal
          let w3 : ℕ → F := fun i => if i = k then evalLC w2 la * evalLC w2 lb else w2 i
          have hag3 : ∀ i < k, w3 i = w2 i := fun i hi => by
            simp only [w3, Nat.ne_of_lt hi, ↓reduceIte]
          have hkBelow : LCBelow (k + 1) [(k, (1 : F))] := by
            intro j c hj
            simp only [List.mem_singleton, Prod.ext_iff] at hj
            obtain ⟨rfl, _⟩ := hj
            omega
          refine ⟨hkBelow, ?_, w3, ?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨lcBelow_mono (Nat.le_succ k) hba2, lcBelow_mono (Nat.le_succ k) hbb, hkBelow⟩
            · exact constraintBelow_mono (Nat.le_succ k) (hcbb c hc')
          · intro i hi
            have hik : i < k := by omega
            exact (hag3 i hik).trans ((hag2 i (Nat.lt_of_lt_of_le hi hmonoA)).trans (hag1 i hi))
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · simp only [Constraint.Holds, evalLC_congr_below hba2 hag3, evalLC_congr_below hbb hag3,
                evalLC_cons, evalLC_nil, one_mul, add_zero, w3, ↓reduceIte]
            · exact (holds_congr_below (hcbb c hc') hag3).mpr (hh2 c hc')
          · simp only [evalLC_cons, evalLC_nil, one_mul, add_zero, w3, ↓reduceIte,
              eva2, evb, Expression.eval]

theorem processOps_complete (vm : VarMap) (env : Environment F) (base : ℕ)
    (hbase : 1 ≤ base)
    (hsigLt : ∀ v sig, signalOfVar vm v = .ok sig → sig < base) :
    ∀ (ops : List (FlatOperation F)) (st : FlattenState F) (cs : List (Constraint F)) (n : ℕ),
      processOps vm ops st = .ok (cs, n) →
      base ≤ st.nextSignal →
      (∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c) →
      (∀ e ∈ FlatOperation.constraints ops, Expression.eval env e = 0) →
      ∀ (w : ℕ → F),
        w 0 = 1 →
        (∀ v sig, signalOfVar vm v = .ok sig → w sig = env.get v) →
        (∀ c ∈ st.constraints, Constraint.Holds w c) →
        ∃ w' : ℕ → F,
          (∀ i < st.nextSignal, w' i = w i) ∧
          (∀ c ∈ cs, Constraint.Holds w' c)
  | [], st, cs, n, h, _, _, _, w, _, _, hhold => by
    simp only [processOps, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨w, fun _ _ => rfl, hhold⟩
  | .witness _ _ :: rest, st, cs, n, h, hbaseSt, hcb, hcons, w, h0, hvar, hhold =>
    processOps_complete vm env base hbase hsigLt rest st cs n h hbaseSt hcb hcons w h0 hvar hhold
  | .assert e :: rest, st, cs, n, h, hbaseSt, hcb, hcons, w, h0, hvar, hhold => by
    unfold processOps lowerAssert at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hf : flattenExpr vm e st with
    | error err => simp [hf] at h
    | ok r =>
      obtain ⟨lc, st1⟩ := r
      simp only [hf] at h
      have hmono := (flattenExpr_constraints_mono vm e st st1 lc hf).1
      obtain ⟨hlcBelow, hcb1, w1, hag1, hh1, ev1⟩ :=
        flattenExpr_complete vm env base hbase hsigLt e st st1 lc hf hbaseSt hcb w h0 hvar hhold
      have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
      have hvar1 : ∀ v sig, signalOfVar vm v = .ok sig → w1 sig = env.get v := fun v sig hs =>
        (hag1 sig (Nat.lt_of_lt_of_le (hsigLt v sig hs) hbaseSt)).trans (hvar v sig hs)
      have he0 : Expression.eval env e = 0 := hcons e (List.mem_cons_self ..)
      have hrow : Constraint.Holds w1 (lc, [(0, (1 : F))], []) := by
        simp only [Constraint.Holds, ev1, he0, evalLC_cons, evalLC_nil, h0_1, mul_one, add_zero]
      have hcbRow : ConstraintBelow st1.nextSignal (lc, [(0, (1 : F))], []) := by
        refine ⟨hlcBelow, ?_, fun _ _ h => by simp at h⟩
        intro i c hi
        simp only [List.mem_singleton, Prod.ext_iff] at hi
        obtain ⟨rfl, _⟩ := hi
        omega
      have hcbNext : ∀ c ∈ (lc, [(0, (1 : F))], []) :: st1.constraints,
          ConstraintBelow st1.nextSignal c := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcbRow
        · exact hcb1 c hc'
      have hhNext : ∀ c ∈ (lc, [(0, (1 : F))], []) :: st1.constraints, Constraint.Holds w1 c := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hrow
        · exact hh1 c hc'
      obtain ⟨w2, hag2, hh2⟩ :=
        processOps_complete vm env base hbase hsigLt rest
          { nextSignal := st1.nextSignal, constraints := (lc, [(0, (1 : F))], []) :: st1.constraints }
          cs n h (Nat.le_trans hbaseSt hmono) hcbNext
          (fun e' he' => hcons e' (List.mem_cons_of_mem _ he')) w1 h0_1 hvar1 hhNext
      exact ⟨w2, fun i hi => (hag2 i (Nat.lt_of_lt_of_le hi hmono)).trans (hag1 i hi), hh2⟩
  | .lookup _ :: _, _, _, _, h, _, _, _, _, _, _, _ => by simp [processOps] at h
  | .interact _ :: _, _, _, _, h, _, _, _, _, _, _, _ => by simp [processOps] at h

/-- **Completeness of `compileConstraintsFromPlan`.** For any valid `CircuitPlan` (in
particular any plan produced by `prepareCircuitPlanFromFlat`), any Clean environment `env`
satisfying `ConstraintsHoldFlat env plan.flatOps` extends to an R1CS witness `w`
satisfying `Sat w cc.constraints` and agreeing with `env` on every circuit variable. -/
theorem compileConstraintsFromPlan_complete {plan : CircuitPlan F} {cc : CompiledConstraints F}
    (hvalid : ValidPlan plan)
    (h : compileConstraintsFromPlan plan = .ok cc)
    {env : Environment F} (henv : ConstraintsHoldFlat env plan.flatOps) :
    ∃ w : ℕ → F, Sat w cc.constraints ∧
      ∀ v sig, signalOfVar plan.vm v = .ok sig → w sig = env.get v := by
  classical
  unfold compileConstraintsFromPlan at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  set base := 1 + plan.vm.numInputs + plan.witnessCount with hbase_def
  cases hp : processOps plan.vm plan.flatOps { nextSignal := base } with
  | error e => simp [hp] at h
  | ok r =>
    obtain ⟨allCs, nVars⟩ := r
    simp only [hp, Except.ok.injEq] at h
    subst h
    let w0 : ℕ → F := fun s =>
      if s = 0 then 1
      else if h : ∃ v, signalOfVar plan.vm v = .ok s then env.get h.choose
      else 0
    have hw0_0 : w0 0 = 1 := by simp [w0]
    have hw0_var : ∀ v sig, signalOfVar plan.vm v = .ok sig → w0 sig = env.get v := by
      intro v sig hs
      have hpos : sig ≠ 0 := by have := (hvalid.sig_bounds v sig hs).1; omega
      have hex : ∃ u, signalOfVar plan.vm u = .ok sig := ⟨v, hs⟩
      simp only [w0, hpos, ↓reduceIte, hex, ↓reduceDIte]
      have heq : hex.choose = v := hvalid.sig_inj hex.choose v sig hex.choose_spec hs
      rw [heq]
    have hcons : ∀ e ∈ FlatOperation.constraints plan.flatOps, Expression.eval env e = 0 :=
      (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp henv).1
    have hsigLt : ∀ v sig, signalOfVar plan.vm v = .ok sig → sig < base := fun v sig hs => by
      have := (hvalid.sig_bounds v sig hs).2
      omega
    have hbaseGe1 : 1 ≤ base := by rw [hbase_def]; omega
    obtain ⟨w', hag, hh⟩ := processOps_complete plan.vm env base hbaseGe1 hsigLt
      plan.flatOps { nextSignal := base } allCs nVars hp (Nat.le_refl base)
      (fun _ h => by simp at h) hcons w0 hw0_0 hw0_var (fun _ h => by simp at h)
    refine ⟨w', ⟨(hag 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hbaseGe1)).trans hw0_0,
      fun c hc => hh c (List.mem_reverse.mp hc)⟩, ?_⟩
    intro v sig hs
    exact (hag sig (hsigLt v sig hs)).trans (hw0_var v sig hs)

end Generic

/-! ## `TopLevelCircuit` soundness (`resolveOutputVars`, `TopLevelCircuit.toR1CS`) -/

section TopLevelSoundness

open TopLevelCircuit (resolveOutputVarsAux resolveOutputVars preparePlan)

variable {p : ℕ} [Fact p.Prime]

private theorem resolveOutputVarsAux_prefix (rawFlatOps : List (FlatOperation (F p)))
    (numInputs totalVars : ℕ) :
    ∀ (nv : ℕ) (u : Std.HashMap ℕ Unit) (er : List (FlatOperation (F p)))
      (or_ : List ℕ) (es : List (Expression (F p))),
      ∃ tail, (resolveOutputVarsAux rawFlatOps numInputs totalVars nv u er or_ es).2 =
        or_.reverse ++ tail
  | _, _, _, _, [] => ⟨[], by simp [resolveOutputVarsAux]⟩
  | nv, u, er, or_, e' :: es' => by
    dsimp only [resolveOutputVarsAux]
    cases e' with
    | var iv' =>
      dsimp only
      split_ifs
      · obtain ⟨t, ht⟩ := resolveOutputVarsAux_prefix rawFlatOps numInputs totalVars nv _ er (iv'.index :: or_) es'
        exact ⟨iv'.index :: t, by rw [ht]; simp⟩
      · obtain ⟨t, ht⟩ := resolveOutputVarsAux_prefix rawFlatOps numInputs totalVars (nv + 1) u _ (nv :: or_) es'
        exact ⟨nv :: t, by rw [ht]; simp⟩
    | _ =>
      obtain ⟨t, ht⟩ := resolveOutputVarsAux_prefix rawFlatOps numInputs totalVars (nv + 1) u _ (nv :: or_) es'
      exact ⟨nv :: t, by rw [ht]; simp⟩

private theorem resolveOutputVarsAux_head_eq (rawFlatOps : List (FlatOperation (F p)))
    (numInputs totalVars nv : ℕ) (u : Std.HashMap ℕ Unit)
    (er : List (FlatOperation (F p))) (x : ℕ) (or_ : List ℕ)
    (es : List (Expression (F p)))
    (hlt : or_.length < (resolveOutputVarsAux rawFlatOps numInputs totalVars nv u er (x :: or_) es).2.length) :
    (resolveOutputVarsAux rawFlatOps numInputs totalVars nv u er (x :: or_) es).2[or_.length]'hlt = x := by
  obtain ⟨tail, htail⟩ := resolveOutputVarsAux_prefix rawFlatOps numInputs totalVars nv u er (x :: or_) es
  simp only [htail, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [List.getElem_append_right (by simp)]
  simp

omit [Fact p.Prime] in
private theorem mem_constraints_of_mem_assert {ops : List (FlatOperation (F p))} {e : Expression (F p)}
    (h : FlatOperation.assert e ∈ ops) : e ∈ FlatOperation.constraints ops := by
  induction ops with
  | nil => simp at h
  | cons op rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact List.mem_cons_self ..
    · cases op <;> simp only [FlatOperation.constraints]
      · exact ih hrest
      · exact List.mem_cons_of_mem _ (ih hrest)
      · exact ih hrest
      · exact ih hrest

private theorem resolveOutputVarsAux_length (rawFlatOps : List (FlatOperation (F p)))
    (numInputs totalVars : ℕ) :
    ∀ (nv : ℕ) (u : Std.HashMap ℕ Unit) (er : List (FlatOperation (F p)))
      (or_ : List ℕ) (es : List (Expression (F p))),
      (resolveOutputVarsAux rawFlatOps numInputs totalVars nv u er or_ es).2.length =
        or_.length + es.length
  | _, _, _, _, [] => by simp [resolveOutputVarsAux]
  | nv, u, er, or_, e' :: es' => by
    dsimp only [resolveOutputVarsAux]
    cases e' with
    | var iv' =>
      dsimp only
      split_ifs
      · rw [resolveOutputVarsAux_length]; simp; omega
      · rw [resolveOutputVarsAux_length]; simp; omega
    | _ => rw [resolveOutputVarsAux_length]; simp; omega

theorem resolveOutputVarsAux_spec (rawFlatOps : List (FlatOperation (F p)))
    (numInputs totalVars : ℕ) :
    ∀ (nextVar : ℕ) (used : Std.HashMap ℕ Unit)
      (extraRev : List (FlatOperation (F p))) (outRev : List ℕ)
      (outExprs : List (Expression (F p)))
      (env : Environment (F p)),
      let res := resolveOutputVarsAux rawFlatOps numInputs totalVars nextVar used extraRev outRev outExprs
      (FlatOperation.interactions res.1 = [] → FlatOperation.interactions rawFlatOps = []) ∧
      (ConstraintsHoldFlat env res.1 →
        ConstraintsHoldFlat env rawFlatOps ∧
        (∀ op ∈ extraRev,
          match op with
          | .assert e => Expression.eval env e = 0
          | _ => True) ∧
        ∀ (k : ℕ) (hk : k < outExprs.length),
          env.get (res.2[outRev.length + k]'(by rw [resolveOutputVarsAux_length]; omega)) =
            Expression.eval env outExprs[k])
  | nextVar, used, extraRev, outRev, [], env => by
    dsimp only [resolveOutputVarsAux]
    refine ⟨?_, ?_⟩
    · intro hint
      split_ifs at hint with he
      · exact hint
      · simp only [FlatOperation.interactions_append, List.append_eq_nil_iff] at hint
        exact hint.1
    · intro hflat
      have hraw : ConstraintsHoldFlat env rawFlatOps := by
        split_ifs at hflat with he
        · exact hflat
        · rw [FlatOperation.constraintsHoldFlat_iff_forall_mem] at hflat ⊢
          simp only [FlatOperation.constraints_append, FlatOperation.lookups_append,
            List.mem_append] at hflat
          exact ⟨fun e he' => hflat.1 e (.inl he'), fun l hl => hflat.2 l (.inl hl)⟩
      have hextra : ∀ op ∈ extraRev, match op with | .assert e => Expression.eval env e = 0 | _ => True := by
        intro op hop
        split_ifs at hflat with he
        · simp [List.isEmpty_iff.mp he] at hop
        · cases op with
          | assert e =>
            have heMem : e ∈ FlatOperation.constraints (rawFlatOps ++ extraRev.reverse) := by
              rw [FlatOperation.constraints_append, List.mem_append]
              right
              exact mem_constraints_of_mem_assert (List.mem_reverse.mpr hop)
            exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp hflat).1 e heMem
          | _ => trivial
      exact ⟨hraw, hextra, fun k hk => by simp at hk⟩
  | nextVar, used, extraRev, outRev, e :: rest, env => by
    -- Helper closing the materialized-output step for any expression `e`.
    have hMat : ∀ (e₀ : Expression (F p)),
        let er' := FlatOperation.assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e₀)) ::
          .witness 1 (.ir [] (.lit #v[.expr e₀])) :: extraRev
        let res := resolveOutputVarsAux rawFlatOps numInputs totalVars (nextVar + 1) used er' (nextVar :: outRev) rest
        (FlatOperation.interactions res.1 = [] → FlatOperation.interactions rawFlatOps = []) ∧
        (ConstraintsHoldFlat env res.1 →
          ConstraintsHoldFlat env rawFlatOps ∧
          (∀ op ∈ extraRev, match op with | .assert e => Expression.eval env e = 0 | _ => True) ∧
          ∀ (k : ℕ) (hk : k < (e₀ :: rest).length),
            env.get (res.2[outRev.length + k]'(by rw [resolveOutputVarsAux_length]; simp at hk ⊢; omega)) =
              Expression.eval env (e₀ :: rest)[k]) := by
      intro e₀
      have ih := resolveOutputVarsAux_spec rawFlatOps numInputs totalVars (nextVar + 1) used
        (.assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e₀)) ::
          .witness 1 (.ir [] (.lit #v[.expr e₀])) :: extraRev)
        (nextVar :: outRev) rest env
      dsimp only at ih ⊢
      obtain ⟨hint, hcons⟩ := ih
      refine ⟨hint, fun hflat => ?_⟩
      obtain ⟨hraw, hextra, hrest⟩ := hcons hflat
      refine ⟨hraw, fun op hop => hextra op (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hop)),
        fun k hk => ?_⟩
      cases k with
      | zero =>
        have hassert : Expression.eval env (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e₀)) = 0 :=
          hextra _ (List.mem_cons_self ..)
        have heq : env.get nextVar = Expression.eval env e₀ := by
          simp only [Expression.eval] at hassert ⊢
          linear_combination hassert
        have hidx := resolveOutputVarsAux_head_eq rawFlatOps numInputs totalVars (nextVar + 1) used
          (.assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e₀)) ::
            .witness 1 (.ir [] (.lit #v[.expr e₀])) :: extraRev)
          nextVar outRev rest (by rw [resolveOutputVarsAux_length]; simp; omega)
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hidx, heq]
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        have hstep := hrest k' hk'
        simp only [List.getElem_cons_succ]
        have hidxEq : outRev.length + (k' + 1) = (nextVar :: outRev).length + k' := by simp; omega
        simpa only [hidxEq] using hstep
    dsimp only [resolveOutputVarsAux]
    cases e with
    | var iv =>
      obtain ⟨v⟩ := iv
      dsimp only
      split_ifs with hreuse
      · have ih := resolveOutputVarsAux_spec rawFlatOps numInputs totalVars nextVar
          (used.insert v ()) extraRev (v :: outRev) rest env
        dsimp only at ih
        obtain ⟨hint, hcons⟩ := ih
        refine ⟨hint, fun hflat => ?_⟩
        obtain ⟨hraw, hextra, hrest⟩ := hcons hflat
        refine ⟨hraw, hextra, fun k hk => ?_⟩
        cases k with
        | zero =>
          have hidx := resolveOutputVarsAux_head_eq rawFlatOps numInputs totalVars nextVar
            (used.insert v ()) extraRev v outRev rest (by rw [resolveOutputVarsAux_length]; simp; omega)
          simp only [Nat.add_zero, List.getElem_cons_zero, Expression.eval]
          rw [hidx]
        | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have hstep := hrest k' hk'
          simp only [List.getElem_cons_succ]
          have hidxEq : outRev.length + (k' + 1) = (v :: outRev).length + k' := by simp; omega
          simpa only [hidxEq] using hstep
      · exact hMat (.var ⟨v⟩)
    | const c => exact hMat (.const c)
    | add a b => exact hMat (.add a b)
    | mul a b => exact hMat (.mul a b)

private theorem resolveOutputVars_length (rawFlatOps : List (FlatOperation (F p)))
    (numInputs : ℕ) (outExprs : List (Expression (F p))) :
    (resolveOutputVars rawFlatOps numInputs outExprs).2.length = outExprs.length := by
  simp [resolveOutputVars, resolveOutputVarsAux_length]

/-- Evaluating `varFromOffset M 0` under `env` reads `env.get 0, ..., env.get (size M - 1)`. -/
theorem eval_varFromOffset_eq_readSignals {M : TypeMap} [ProvableType M]
    (env : Environment (F p)) (w : ℕ → F p) (start : ℕ)
    (h : ∀ j < size M, env.get j = w (start + j)) :
    eval env (varFromOffset M 0 : M (Expression (F p))) = readSignals M w start := by
  simp only [CircuitType.eval_expression, ProvableType.Clean.eval, varFromOffset,
    ProvableType.toElements_fromElements, readSignals]
  congr 1
  ext i hi
  simp only [Vector.getElem_map, Vector.getElem_mapRange, Vector.getElem_ofFn,
    Nat.zero_add, Expression.eval]
  exact h i hi

omit [Fact p.Prime] in
/-- Relate `readSignals (ProvablePair Pub Prv)` under the canonical `ProvablePair.instance`
to `(readSignals Pub, readSignals Prv)`. -/
theorem readSignals_pair {Pub Prv : TypeMap} [ProvableType Pub] [ProvableType Prv]
    (w : ℕ → F p) (start : ℕ) :
    readSignals (ProvablePair Pub Prv) w start =
      (readSignals Pub w start, readSignals Prv w (start + size Pub)) := by
  have hto : toElements (M := ProvablePair Pub Prv) (readSignals (ProvablePair Pub Prv) w start) =
      toElements (M := ProvablePair Pub Prv)
        (readSignals Pub w start, readSignals Prv w (start + size Pub)) := by
    rw [readSignals, ProvableType.toElements_fromElements]
    change Vector.ofFn (fun i : Fin (size Pub + size Prv) => w (start + i.val)) =
      toElements (readSignals Pub w start) ++ toElements (readSignals Prv w (start + size Pub))
    rw [readSignals, readSignals,
      ProvableType.toElements_fromElements, ProvableType.toElements_fromElements]
    ext i hi
    simp only [Vector.getElem_ofFn, Vector.getElem_append]
    split_ifs with hlt
    · rfl
    · congr 1
      omega
  have hfrom := congrArg (fromElements (M := ProvablePair Pub Prv)) hto
  rw [ProvableType.fromElements_toElements, ProvableType.fromElements_toElements] at hfrom
  exact hfrom

/-- **Soundness of `TopLevelCircuit.toR1CS`** (unoptimized `--O0`).

Any witness `w` satisfying the exported R1CS constraints satisfies `top.Spec pub prv out`,
assuming **only** `top.PublicAssumptions pub` (no private-input assumption), where:
- `out = readSignals Output w 1` (`.r1cs` signals `1 .. nOutputs`),
- `pub = readSignals PubInput w (1 + size Output)` (`.r1cs` signals
  `1 + nOutputs .. nOutputs + nPubInputs`),
- `prv = readSignals PrvInput w (1 + size Output + size PubInput)` (`.r1cs` signals
  `1 + nOutputs + nPubInputs .. nOutputs + nPubInputs + nPrvInputs`),
- `cc.fieldPrime = p`, `cc.nOutputs = size Output`, `cc.nPubInputs = size PubInput`,
  and `cc.nPrvInputs = size PrvInput`. -/
theorem TopLevelCircuit.soundness_r1cs
    {PubInput PrvInput Output : TypeMap}
    [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]
    (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    {opts : TopLevelOptions}
    {cc : CompiledConstraints (F p)}
    (h : top.toR1CS opts = .ok cc)
    {w : ℕ → F p} (hw : Sat w cc.constraints)
    (hA : top.PublicAssumptions (readSignals PubInput w (1 + size Output))) :
    cc.fieldPrime = p ∧
    cc.nOutputs = size Output ∧
    cc.nPubInputs = size PubInput ∧
    cc.nPrvInputs = size PrvInput ∧
    top.Spec
      (readSignals PubInput w (1 + size Output))
      (readSignals PrvInput w (1 + size Output + size PubInput))
      (readSignals Output w 1) := by
  unfold TopLevelCircuit.toR1CS at h
  simp only [bind, Except.bind] at h
  cases hplan : top.preparePlan "TopLevelCircuit.toR1CS" opts with
  | error e => simp [hplan] at h
  | ok plan =>
    simp only [hplan] at h
    unfold TopLevelCircuit.preparePlan at hplan
    dsimp only at hplan
    set numInputs := size (ProvablePair PubInput PrvInput)
    set inputVar : Var (ProvablePair PubInput PrvInput) (F p) :=
      varFromOffset (ProvablePair PubInput PrvInput) 0
    set rawFlatOps := Operations.toFlat ((top.main inputVar).operations numInputs)
    set outVar : Output (Expression (F p)) := top.output inputVar numInputs
    set outExprs := (toElements outVar).toList
    set res := resolveOutputVars rawFlatOps numInputs outExprs
    obtain ⟨hvalid, hflatEq, _, houtVarsEq, _, htail⟩ :=
      prepareCircuitPlanFromFlat_valid hplan
    obtain ⟨hPrvEq, hPubEq, hInSig⟩ := htail rfl
    obtain ⟨hflatHold, hint⟩ := compileConstraintsFromPlan_sound h hw
    let env := envOfWitness plan.vm w
    let totalVars0 := numInputs + rawFlatOps.foldl (fun (w : ℕ) (op : FlatOperation (F p)) =>
      match op with | .witness m _ => w + m | _ => w) 0
    have hresSpec := resolveOutputVarsAux_spec rawFlatOps numInputs totalVars0 totalVars0 {} [] [] outExprs env
    dsimp only at hresSpec
    have hresLen : res.2.length = size Output := by
      rw [show res = resolveOutputVars rawFlatOps numInputs outExprs from rfl,
        resolveOutputVars_length]
      simp [outExprs]
    have hPubSize : size (ProvablePair PubInput PrvInput) - size PrvInput = size PubInput := by
      change (size PubInput + size PrvInput) - size PrvInput = size PubInput
      omega
    have hmeta : cc.fieldPrime = p ∧ cc.nOutputs = size Output ∧
        cc.nPubInputs = size PubInput ∧ cc.nPrvInputs = size PrvInput := by
      unfold compileConstraintsFromPlan at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      cases hp : processOps plan.vm plan.flatOps
          { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } with
      | error e => simp [hp] at h
      | ok r =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        refine ⟨hvalid.prime_eq, ?_, ?_, hPrvEq⟩
        · rw [hvalid.numOutputs_eq, houtVarsEq, hresLen]
        · rw [hPubEq, hPubSize]
    refine ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2, ?_⟩
    rw [hflatEq] at hflatHold hint
    have hrawHold : ConstraintsHoldFlat env rawFlatOps := (hresSpec.2 hflatHold).1
    have hrawInt : FlatOperation.interactions rawFlatOps = [] := hresSpec.1 hint
    have hinEval : eval env inputVar =
        (readSignals PubInput w (1 + size Output),
          readSignals PrvInput w (1 + size Output + size PubInput)) := by
      rw [← readSignals_pair]
      apply eval_varFromOffset_eq_readSignals env w (1 + size Output)
      intro j hj
      have hsig := hInSig j hj
      rw [hresLen] at hsig
      exact envOfWitness_get_of_signalOfVar hsig
    have houtEval : eval env outVar = readSignals Output w 1 := by
      simp only [CircuitType.eval_expression, ProvableType.Clean.eval, readSignals]
      congr 1
      ext k hk
      simp only [Vector.getElem_map, Vector.getElem_ofFn]
      have hkOut : k < outExprs.length := by simp [outExprs, hk]
      have hgetOut := (hresSpec.2 hflatHold).2.2 k hkOut
      simp only [List.length_nil, Nat.zero_add] at hgetOut
      have hkVar : k < plan.vm.outputVars.length := by
        rw [houtVarsEq]
        change k < res.2.length
        omega
      have hsigOut := hvalid.output_sig k hkVar
      have hvarEq : plan.vm.outputVars[k] = res.2[k]'(by omega) := by
        simp [houtVarsEq]
      rw [hvarEq] at hsigOut
      have hEnvAt : env.get (res.2[k]'(by omega)) = w (1 + k) :=
        envOfWitness_get_of_signalOfVar hsigOut
      have hexprEq : outExprs[k]'hkOut = (toElements outVar)[k] := by
        simp [outExprs]
      rw [← hEnvAt, ← hexprEq]
      exact hgetOut.symm
    have hhold := Circuit.constraintsHold_toFlat_iff.mp hrawHold
    have hg : ((top.main inputVar).operations numInputs).FullGuarantees env := by
      rw [← FlatOperation.guarantees_toFlat, FlatOperation.guarantees_iff_forall_mem, hrawInt]
      simp
    have hinEval' : Eval.eval env inputVar =
        (readSignals PubInput w (1 + size Output),
          readSignals PrvInput w (1 + size Output + size PubInput)) := by
      rw [CircuitType.eval_var_expression]
      exact hinEval
    have hspec := (top.soundness numInputs env inputVar _ hinEval'
      hA (Circuit.can_replace_soundness hhold hg)).1
    rw [CircuitType.eval_var_expression] at hspec
    change top.Spec (readSignals PubInput w (1 + size Output))
      (readSignals PrvInput w (1 + size Output + size PubInput)) (eval env outVar) at hspec
    rw [houtEval] at hspec
    exact hspec

/-- **End-to-end soundness through any certified optimization / wire-compaction pass.**
Given a `TopLevelCircuit` compiled to `cc` and any R1CS `cs'` proved `RenumberEquisat` to
`cc.constraints` on public signals `· ≤ cc.nOutputs + cc.nPubInputs`, any witness `w'`
satisfying `cs'` yields a private input `prv` such that `top.Spec pub prv out` holds on
the public signals read directly from `w'`, assuming only `top.PublicAssumptions pub`. -/
theorem TopLevelCircuit.soundness_r1cs_renumberEquisat
    {PubInput PrvInput Output : TypeMap}
    [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]
    (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    {opts : TopLevelOptions}
    {cc : CompiledConstraints (F p)}
    (h : top.toR1CS opts = .ok cc)
    {cs' : List (Constraint (F p))}
    (heq : RenumberEquisat (fun s => s ≤ cc.nOutputs + cc.nPubInputs) cc.constraints cs')
    {w' : ℕ → F p} (hw' : Sat w' cs')
    (hA : top.PublicAssumptions (readSignals PubInput w' (1 + size Output))) :
    ∃ prv : PrvInput (F p),
      top.Spec (readSignals PubInput w' (1 + size Output)) prv (readSignals Output w' 1) := by
  obtain ⟨w, hagree, hw⟩ := heq.backward w' hw'
  have hmeta : cc.nOutputs = size Output ∧ cc.nPubInputs = size PubInput := by
    unfold TopLevelCircuit.toR1CS at h
    simp only [bind, Except.bind] at h
    cases hplan : top.preparePlan "TopLevelCircuit.toR1CS" opts with
    | error e => simp [hplan] at h
    | ok plan =>
      simp only [hplan] at h
      unfold TopLevelCircuit.preparePlan at hplan
      dsimp only at hplan
      obtain ⟨hvalid, _, _, houtVarsEq, _, htail⟩ := prepareCircuitPlanFromFlat_valid hplan
      obtain ⟨_, hPubEq, _⟩ := htail rfl
      have hresLen : (resolveOutputVars
          (Operations.toFlat ((top.main (varFromOffset (ProvablePair PubInput PrvInput) 0)).operations
            (size (ProvablePair PubInput PrvInput))))
          (size (ProvablePair PubInput PrvInput))
          (toElements (M := Output) (top.output (varFromOffset (ProvablePair PubInput PrvInput) 0)
            (size (ProvablePair PubInput PrvInput)))).toList).2.length = size Output := by
        rw [resolveOutputVars_length]
        simp
      unfold compileConstraintsFromPlan at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      cases hp : processOps plan.vm plan.flatOps
          { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } with
      | error e => simp [hp] at h
      | ok r =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        refine ⟨by rw [hvalid.numOutputs_eq, houtVarsEq, hresLen], ?_⟩
        change plan.numPubInputs = size PubInput
        rw [hPubEq]
        change (size PubInput + size PrvInput) - size PrvInput = size PubInput
        omega
  have houtEq : readSignals Output w 1 = readSignals Output w' 1 :=
    readSignals_congr Output fun i hi => hagree (1 + i) (by omega)
  have hpubEq : readSignals PubInput w (1 + size Output) = readSignals PubInput w' (1 + size Output) :=
    readSignals_congr PubInput fun i hi => hagree (1 + size Output + i) (by omega)
  have hA' : top.PublicAssumptions (readSignals PubInput w (1 + size Output)) := by
    rw [hpubEq]
    exact hA
  obtain ⟨_, _, _, _, hspec⟩ := TopLevelCircuit.soundness_r1cs top h hw hA'
  rw [hpubEq, houtEq] at hspec
  exact ⟨readSignals PrvInput w (1 + size Output + size PubInput), hspec⟩

end TopLevelSoundness

end Backends.Circom
