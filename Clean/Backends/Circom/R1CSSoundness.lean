/-
Soundness and completeness of the R1CS export (`compileConstraintsFromPlan` and
`TopLevelCircuit.toR1CS`) across all optimization levels (`--O0`/`--O1`/`--O2`)
and wire compaction.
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
      exact ⟨hv, decide_eq_false_iff_not.mp hnot⟩
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      rw [hisPrv v hv]
      exact decide_eq_false hnot
  have hothMem : ∀ v, v ∈ otherWitnessVars ↔ numInputs ≤ v ∧ v < totalVars ∧ v ∉ outputVars := by
    intro v
    simp only [otherWitnessVars, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hnot⟩
      have hlt : numInputs + i < totalVars := by omega
      rw [hisOut _ hlt] at hnot
      exact ⟨Nat.le_add_right _ _, hlt, decide_eq_false_iff_not.mp hnot⟩
    · rintro ⟨hge, hlt, hnot⟩
      refine ⟨⟨v - numInputs, by omega, by omega⟩, ?_⟩
      rw [hisOut _ hlt]
      exact decide_eq_false hnot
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
    by_contra hne; exact hPrime (Ne.symm hne)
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
          rw [Array.size_replicate]
          exact (hordMem v).mp hv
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

/-! ## Symbolic product absorption semantics, monotonicity, and soundness -/

/-- Evaluate a list of product terms `Σ cᵢ · (⟨aᵢ, w⟩ · ⟨bᵢ, w⟩)`. -/
def evalProds (w : ℕ → F) (ps : List (F × LinComb F × LinComb F)) : F :=
  (ps.map fun (c, a, b) => c * (evalLC w a * evalLC w b)).sum

/-- Evaluate a `SymResult` as `⟨s.lin, w⟩ + evalProds w s.prods`. -/
def evalSym (w : ℕ → F) (s : SymResult F) : F :=
  evalLC w s.lin + evalProds w s.prods

@[simp] theorem evalProds_nil (w : ℕ → F) : evalProds w [] = 0 := rfl

@[simp] theorem evalProds_cons (w : ℕ → F) (p : F × LinComb F × LinComb F)
    (ps : List (F × LinComb F × LinComb F)) :
    evalProds w (p :: ps) = p.1 * (evalLC w p.2.1 * evalLC w p.2.2) + evalProds w ps := by
  simp [evalProds]

@[simp] theorem evalProds_append (w : ℕ → F) (p1 p2 : List (F × LinComb F × LinComb F)) :
    evalProds w (p1 ++ p2) = evalProds w p1 + evalProds w p2 := by
  simp [evalProds, List.map_append, List.sum_append]

@[simp] theorem evalProds_reverse (w : ℕ → F) (ps : List (F × LinComb F × LinComb F)) :
    evalProds w ps.reverse = evalProds w ps := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.reverse_cons, evalProds_append, evalProds_cons, evalProds_nil, add_zero, ih]
    ring

theorem evalLC_coalesceSortedAux (w : ℕ → F) :
    ∀ (rest : LinComb F) (curSig : ℕ) (curCoeff : F) (acc : LinComb F),
      evalLC w (coalesceSortedAux curSig curCoeff acc rest) =
        evalLC w acc + curCoeff * w curSig + evalLC w rest
  | [], curSig, curCoeff, acc => by
    unfold coalesceSortedAux
    split_ifs with h
    · have hrev : evalLC w acc.reverse = evalLC w acc := ((List.reverse_perm acc).map _).sum_eq
      rw [hrev, h]; simp
    · have hrev : evalLC w ((curSig, curCoeff) :: acc).reverse = evalLC w ((curSig, curCoeff) :: acc) :=
        ((List.reverse_perm _).map _).sum_eq
      rw [hrev, evalLC_cons, evalLC_nil]
      ring
  | (i, c) :: rest, curSig, curCoeff, acc => by
    unfold coalesceSortedAux
    split_ifs with hij hc
    · subst hij
      rw [evalLC_coalesceSortedAux, evalLC_cons]
      ring
    · rw [evalLC_coalesceSortedAux, evalLC_cons, hc]
      ring
    · rw [evalLC_coalesceSortedAux, evalLC_cons, evalLC_cons]
      ring

@[simp] theorem evalLC_normalizeLinComb (w : ℕ → F) (raw : LinComb F) :
    evalLC w (normalizeLinComb raw) = evalLC w raw := by
  unfold normalizeLinComb
  have hperm : (raw.mergeSort fun a b => a.1 ≤ b.1).Perm raw := List.mergeSort_perm raw _
  have hev : evalLC w (raw.mergeSort fun a b => a.1 ≤ b.1) = evalLC w raw :=
    (hperm.map _).sum_eq
  cases hs : raw.mergeSort (fun a b => a.1 ≤ b.1) with
  | nil => rw [← hev, hs]
  | cons hd tl =>
    obtain ⟨i, c⟩ := hd
    rw [evalLC_coalesceSortedAux, evalLC_nil, zero_add, ← evalLC_cons, ← hs, hev]

theorem evalLC_pushScaledLin (w : ℕ → F) (k : F) (lc acc : LinComb F) :
    evalLC w (pushScaledLin k lc acc) = evalLC w acc + k * evalLC w lc := by
  induction lc generalizing acc with
  | nil => simp [pushScaledLin]
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    unfold pushScaledLin at ih ⊢
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs with hkc
    · simp only [evalLC_cons]
      linear_combination -(w i) * hkc
    · simp only [evalLC_cons]
      ring

theorem evalProds_pushScaledProds (w : ℕ → F) (k : F)
    (ps acc : List (F × LinComb F × LinComb F)) :
    evalProds w (pushScaledProds k ps acc) = evalProds w acc + k * evalProds w ps := by
  induction ps generalizing acc with
  | nil => simp [pushScaledProds]
  | cons hd tl ih =>
    obtain ⟨c, x, y⟩ := hd
    unfold pushScaledProds at ih ⊢
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs with hkc
    · simp only [evalProds_cons]
      linear_combination -(evalLC w x * evalLC w y) * hkc
    · simp only [evalProds_cons]
      ring

theorem constOf?_eq_some {lc : LinComb F} {k : F} {w : ℕ → F} (h0 : w 0 = 1)
    (h : constOf? lc = some k) : evalLC w lc = k := by
  unfold constOf? at h
  match lc with
  | [] =>
    simp only [Option.some.injEq] at h
    subst h; rfl
  | [(0, c)] =>
    simp only [Option.some.injEq] at h
    subst h
    simp [h0]
  | [(_ + 1, _)] => simp at h
  | _ :: _ :: _ => simp at h

theorem symConst?_eq_some {s : SymResult F} {k : F} {w : ℕ → F} (h0 : w 0 = 1)
    (h : symConst? s = some k) : evalSym w s = k := by
  unfold symConst? at h
  split_ifs at h with hempty
  have hnil : s.prods = [] := List.isEmpty_iff.mp hempty
  simp only [evalSym, hnil, evalProds_nil, add_zero]
  exact constOf?_eq_some h0 h

theorem holds_prodRow (w : ℕ → F) (c : F) (a b lin : LinComb F) :
    Constraint.Holds w (prodRow c a b lin) ↔ evalLC w lin + c * (evalLC w a * evalLC w b) = 0 := by
  unfold prodRow
  split_ifs with h1 h2
  · subst h1
    simp only [Constraint.Holds, evalLC_scaleLinComb]
    constructor <;> intro h <;> linear_combination h
  · subst h2
    simp only [Constraint.Holds]
    constructor <;> intro h <;> linear_combination -h
  · simp only [Constraint.Holds, evalLC_scaleLinComb]
    constructor <;> intro h <;> linear_combination h

theorem holds_defRow (w : ℕ → F) (c : F) (a b : LinComb F) (k : ℕ) :
    Constraint.Holds w (defRow c a b k) ↔ c * (evalLC w a * evalLC w b) = w k := by
  simp only [defRow, Constraint.Holds, evalLC_scaleLinComb, evalLC_cons, evalLC_nil,
    one_mul, add_zero, mul_assoc]

theorem holds_absorbingDefRow (w : ℕ → F) (c : F) (a b lin : LinComb F) (k : ℕ) :
    Constraint.Holds w (absorbingDefRow c a b lin k) ↔
      w k = evalLC w lin + c * (evalLC w a * evalLC w b) := by
  simp only [absorbingDefRow, Constraint.Holds, evalLC_scaleLinComb, evalLC_addLinCombs,
    evalLC_cons, evalLC_nil, one_mul, add_zero]
  constructor <;> intro h <;> linear_combination -h

omit [FiniteField F] in
theorem splitLastCons_eq {α : Type} :
    ∀ (x : α) (xs : List α),
      (splitLastCons x xs).1 ++ [(splitLastCons x xs).2] = x :: xs
  | x, [] => rfl
  | x, y :: rest => by
    simp only [splitLastCons, List.cons_append, List.cons.injEq, true_and]
    exact splitLastCons_eq y rest

theorem addRow_nextSignal (row : Constraint F) (st : FlattenState F) :
    (addRow row st).nextSignal = st.nextSignal := by
  rcases row with ⟨a, b, c⟩
  unfold addRow
  dsimp only
  cases ha : constOf? a with
  | none => rfl
  | some va =>
    cases hb : constOf? b with
    | none => rfl
    | some vb =>
      cases hc : constOf? c with
      | none => rfl
      | some vc => dsimp only; split_ifs <;> rfl

theorem addRow_constraints_mono (row : Constraint F) (st : FlattenState F) :
    ∀ c ∈ st.constraints, c ∈ (addRow row st).constraints := by
  intro c hc
  rcases row with ⟨a, b, d⟩
  unfold addRow
  dsimp only
  cases ha : constOf? a with
  | none => exact List.mem_cons_of_mem _ hc
  | some va =>
    cases hb : constOf? b with
    | none => exact List.mem_cons_of_mem _ hc
    | some vb =>
      cases hd : constOf? d with
      | none => exact List.mem_cons_of_mem _ hc
      | some vd =>
        dsimp only
        split_ifs
        · exact hc
        · exact List.mem_cons_of_mem _ hc

/-- `addRow` preserves constraint satisfaction identically (both tautology dropping and
canonical `unsatRow` folding preserve truth under any witness with `w 0 = 1`). -/
theorem holds_addRow_iff {w : ℕ → F} (h0 : w 0 = 1) (row : Constraint F) (st : FlattenState F) :
    (∀ c ∈ (addRow row st).constraints, Constraint.Holds w c) ↔
      Constraint.Holds w row ∧ ∀ c ∈ st.constraints, Constraint.Holds w c := by
  rcases row with ⟨a, b, d⟩
  unfold addRow
  cases ha : constOf? a with
  | none =>
    simp only [ha, List.mem_cons, forall_eq_or_imp]
  | some va =>
    cases hb : constOf? b with
    | none => simp only [ha, hb, List.mem_cons, forall_eq_or_imp]
    | some vb =>
      cases hd : constOf? d with
      | none => simp only [ha, hb, hd, List.mem_cons, forall_eq_or_imp]
      | some vd =>
        simp only [ha, hb, hd]
        have eva : evalLC w a = va := constOf?_eq_some h0 ha
        have evb : evalLC w b = vb := constOf?_eq_some h0 hb
        have evd : evalLC w d = vd := constOf?_eq_some h0 hd
        split_ifs with heq
        · simp only [Constraint.Holds, eva, evb, evd, heq, true_and]
        · simp only [List.mem_cons, forall_eq_or_imp, unsatRow, Constraint.Holds,
            evalLC_nil, evalLC_cons, h0, mul_one, add_zero, zero_mul, eva, evb, evd]
          have h01 : (0 : F) ≠ 1 := zero_ne_one
          constructor
          · rintro ⟨hfalse, _⟩; exact absurd hfalse h01
          · rintro ⟨hfalse, _⟩; exact absurd hfalse heq

theorem prodDefRows_mono :
    ∀ (ps : List (F × LinComb F × LinComb F)) (st : FlattenState F),
      st.nextSignal ≤ (prodDefRows ps st).2.nextSignal ∧
      ∀ c ∈ st.constraints, c ∈ (prodDefRows ps st).2.constraints
  | [], st => ⟨Nat.le_refl _, fun _ hc => hc⟩
  | (c, a, b) :: ps, st => by
    simp only [prodDefRows]
    set st1 : FlattenState F :=
      { nextSignal := st.nextSignal + 1, constraints := defRow c a b st.nextSignal :: st.constraints }
    have ih := prodDefRows_mono ps st1
    exact ⟨Nat.le_trans (Nat.le_succ _) ih.1, fun con hcon => ih.2 con (List.mem_cons_of_mem _ hcon)⟩

theorem prodDefRows_eval {w : ℕ → F} :
    ∀ (ps : List (F × LinComb F × LinComb F)) (st : FlattenState F),
      (∀ c ∈ (prodDefRows ps st).2.constraints, Constraint.Holds w c) →
      evalLC w (prodDefRows ps st).1 = evalProds w ps
  | [], _, _ => rfl
  | (c, a, b) :: ps, st, hh => by
    simp only [prodDefRows] at hh ⊢
    set st' : FlattenState F :=
      { nextSignal := st.nextSignal + 1, constraints := defRow c a b st.nextSignal :: st.constraints }
    have hrow : Constraint.Holds w (defRow c a b st.nextSignal) :=
      hh _ ((prodDefRows_mono ps st').2 _ (List.mem_cons_self ..))
    rw [holds_defRow] at hrow
    have ih := prodDefRows_eval ps st' hh
    rw [evalLC_cons, one_mul, evalProds_cons, ih, hrow]

theorem symOperand_mono (s : SymResult F) (st : FlattenState F) :
    st.nextSignal ≤ (symOperand s st).2.nextSignal ∧
    ∀ c ∈ st.constraints, c ∈ (symOperand s st).2.constraints := by
  unfold symOperand
  cases hp : s.prods with
  | nil => exact ⟨Nat.le_refl _, fun _ hc => hc⟩
  | cons p ps =>
    dsimp only
    have hpd := prodDefRows_mono (splitLastCons p ps).1 st
    exact ⟨Nat.le_trans hpd.1 (Nat.le_succ _), fun c hc => List.mem_cons_of_mem _ (hpd.2 c hc)⟩

theorem symOperand_eval {w : ℕ → F} (s : SymResult F) (st : FlattenState F)
    (hh : ∀ c ∈ (symOperand s st).2.constraints, Constraint.Holds w c) :
    evalLC w (symOperand s st).1 = evalSym w s := by
  unfold symOperand at hh ⊢
  cases hp : s.prods with
  | nil => simp [evalSym, hp]
  | cons p ps =>
    cases hsp : splitLastCons p ps with
    | mk init last =>
      rcases last with ⟨c, a, b⟩
      simp only [hp, hsp] at hh ⊢
      set r := prodDefRows init st
      have hrow : Constraint.Holds w
          (absorbingDefRow c a b (addLinCombs s.lin r.1) r.2.nextSignal) :=
        hh _ (List.mem_cons_self ..)
      have hsub : ∀ con ∈ r.2.constraints, Constraint.Holds w con :=
        fun con hcon => hh con (List.mem_cons_of_mem _ hcon)
      have hpd := prodDefRows_eval init st hsub
      rw [holds_absorbingDefRow, evalLC_addLinCombs, hpd] at hrow
      have hsplit : p :: ps = init ++ [(c, a, b)] := by
        have := splitLastCons_eq p ps
        rw [hsp] at this
        exact this.symm
      simp only [evalLC_cons, evalLC_nil, one_mul, add_zero, evalSym, hp, hsplit,
        evalProds_append, evalProds_cons, evalProds_nil, add_zero]
      rw [hrow]
      ring

theorem symExprAcc_mono (vm : VarMap) :
    ∀ (e : Expression F) (accLin : LinComb F) (accProds : List (F × LinComb F × LinComb F))
      (st st' : FlattenState F) (lin' : LinComb F) (prods' : List (F × LinComb F × LinComb F)),
      symExprAcc vm e accLin accProds st = .ok (lin', prods', st') →
      st.nextSignal ≤ st'.nextSignal ∧ ∀ c ∈ st.constraints, c ∈ st'.constraints
  | var i, accLin, accProds, st, st', lin', prods', h => by
    unfold symExprAcc at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hs : signalOfVar vm i.index with
    | error e => simp [hs] at h
    | ok sig =>
      simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨Nat.le_refl _, fun _ hc => hc⟩
  | Expression.const _, accLin, accProds, st, st', lin', prods', h => by
    simp only [symExprAcc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ hc => hc⟩
  | add a b, accLin, accProds, st, st', lin', prods', h => by
    unfold symExprAcc at h
    simp only [bind, Except.bind] at h
    cases ha : symExprAcc vm a accLin accProds st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨lin1, prods1, st1⟩ := ra
      simp only [ha] at h
      have h1 := symExprAcc_mono vm a accLin accProds st st1 lin1 prods1 ha
      have h2 := symExprAcc_mono vm b lin1 prods1 st1 st' lin' prods' h
      exact ⟨Nat.le_trans h1.1 h2.1, fun c hc => h2.2 c (h1.2 c hc)⟩
  | mul a b, accLin, accProds, st, st', lin', prods', h => by
    unfold symExprAcc at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : symExprAcc vm a [] [] st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨linA, prodsA, st1⟩ := ra
      simp only [ha] at h
      cases hb : symExprAcc vm b [] [] st1 with
      | error e => simp [hb] at h
      | ok rb =>
        obtain ⟨linB, prodsB, st2⟩ := rb
        simp only [hb] at h
        have h1 := symExprAcc_mono vm a [] [] st st1 linA prodsA ha
        have h2 := symExprAcc_mono vm b [] [] st1 st2 linB prodsB hb
        set sa : SymResult F := ⟨normalizeLinComb linA, prodsA.reverse⟩
        set sb : SymResult F := ⟨normalizeLinComb linB, prodsB.reverse⟩
        cases hca : symConst? sa with
        | some ca =>
          simp only [hca] at h
          split_ifs at h <;>
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            exact ⟨Nat.le_trans h1.1 h2.1, fun c hc => h2.2 c (h1.2 c hc)⟩
        | none =>
          cases hcb : symConst? sb with
          | some cb =>
            simp only [hca, hcb] at h
            split_ifs at h <;>
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, rfl⟩ := h
              exact ⟨Nat.le_trans h1.1 h2.1, fun c hc => h2.2 c (h1.2 c hc)⟩
          | none =>
            simp only [hca, hcb, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            have h3 := symOperand_mono sa st2
            have h4 := symOperand_mono sb (symOperand sa st2).2
            exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans h3.1 h4.1)),
              fun c hc => h4.2 c (h3.2 c (h2.2 c (h1.2 c hc)))⟩

theorem symExpr_mono (vm : VarMap) (e : Expression F) (st st' : FlattenState F) (s : SymResult F)
    (h : symExpr vm e st = .ok (s, st')) :
    st.nextSignal ≤ st'.nextSignal ∧ ∀ c ∈ st.constraints, c ∈ st'.constraints := by
  unfold symExpr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ha : symExprAcc vm e [] [] st with
  | error err => simp [ha] at h
  | ok r =>
    obtain ⟨lin, prods, st1⟩ := r
    simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact symExprAcc_mono vm e [] [] st st1 lin prods ha

theorem symExprAcc_eval (vm : VarMap) {w : ℕ → F} (h0 : w 0 = 1) :
    ∀ (e : Expression F) (accLin : LinComb F) (accProds : List (F × LinComb F × LinComb F))
      (st st' : FlattenState F) (lin' : LinComb F) (prods' : List (F × LinComb F × LinComb F)),
      symExprAcc vm e accLin accProds st = .ok (lin', prods', st') →
      (∀ c ∈ st'.constraints, Constraint.Holds w c) →
      evalLC w lin' + evalProds w prods' =
        evalLC w accLin + evalProds w accProds + Expression.eval (envOfWitness vm w) e
  | var i, accLin, accProds, st, st', lin', prods', h, _ => by
    unfold symExprAcc at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hs : signalOfVar vm i.index with
    | error e => simp [hs] at h
    | ok sig =>
      simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      simp only [evalLC_cons, one_mul, Expression.eval, ← envOfWitness_get_of_signalOfVar hs]
      ring
  | Expression.const k, accLin, accProds, st, st', lin', prods', h, _ => by
    simp only [symExprAcc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    split_ifs with hk
    · subst hk; simp [Expression.eval]
    · simp only [evalLC_cons, h0, mul_one, Expression.eval]
      ring
  | add a b, accLin, accProds, st, st', lin', prods', h, hh => by
    unfold symExprAcc at h
    simp only [bind, Except.bind] at h
    cases ha : symExprAcc vm a accLin accProds st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨lin1, prods1, st1⟩ := ra
      simp only [ha] at h
      have hmono := (symExprAcc_mono vm b lin1 prods1 st1 st' lin' prods' h).2
      have eva := symExprAcc_eval vm h0 a accLin accProds st st1 lin1 prods1 ha
        (fun c hc => hh c (hmono c hc))
      have evb := symExprAcc_eval vm h0 b lin1 prods1 st1 st' lin' prods' h hh
      simp only [Expression.eval]
      rw [evb, eva]
      ring
  | mul a b, accLin, accProds, st, st', lin', prods', h, hh => by
    unfold symExprAcc at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : symExprAcc vm a [] [] st with
    | error e => simp [ha] at h
    | ok ra =>
      obtain ⟨linA, prodsA, st1⟩ := ra
      simp only [ha] at h
      cases hb : symExprAcc vm b [] [] st1 with
      | error e => simp [hb] at h
      | ok rb =>
        obtain ⟨linB, prodsB, st2⟩ := rb
        simp only [hb] at h
        have hmonoB := (symExprAcc_mono vm b [] [] st1 st2 linB prodsB hb).2
        set sa : SymResult F := ⟨normalizeLinComb linA, prodsA.reverse⟩
        set sb : SymResult F := ⟨normalizeLinComb linB, prodsB.reverse⟩
        cases hca : symConst? sa with
        | some ca =>
          simp only [hca] at h
          split_ifs at h with h0a
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have eva := symExprAcc_eval vm h0 a [] [] st st1 linA prodsA ha
              (fun c hc => hh c (hmonoB c hc))
            have hka := symConst?_eq_some h0 hca
            simp only [evalSym, sa, evalLC_normalizeLinComb, evalProds_reverse, eva, evalLC_nil, evalProds_nil,
              zero_add] at hka
            rw [h0a] at hka
            simp only [Expression.eval, hka, zero_mul, add_zero]
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have eva := symExprAcc_eval vm h0 a [] [] st st1 linA prodsA ha
              (fun c hc => hh c (hmonoB c hc))
            have evb := symExprAcc_eval vm h0 b [] [] st1 st2 linB prodsB hb hh
            have hka := symConst?_eq_some h0 hca
            simp only [evalSym, sa, evalLC_normalizeLinComb, evalProds_reverse, eva, evalLC_nil, evalProds_nil,
              zero_add] at hka
            simp only [evalLC_nil, evalProds_nil, zero_add] at evb
            simp only [evalLC_pushScaledLin, evalLC_normalizeLinComb, evalProds_pushScaledProds,
              evalProds_reverse, Expression.eval, hka, ← evb]
            ring
        | none =>
          cases hcb : symConst? sb with
          | some cb =>
            simp only [hca, hcb] at h
            split_ifs at h with h0b
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have evb := symExprAcc_eval vm h0 b [] [] st1 st2 linB prodsB hb hh
              have hkb := symConst?_eq_some h0 hcb
              simp only [evalSym, sb, evalLC_normalizeLinComb, evalProds_reverse, evb, evalLC_nil, evalProds_nil,
                zero_add] at hkb
              rw [h0b] at hkb
              simp only [Expression.eval, hkb, mul_zero, add_zero]
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have eva := symExprAcc_eval vm h0 a [] [] st st1 linA prodsA ha
                (fun c hc => hh c (hmonoB c hc))
              have evb := symExprAcc_eval vm h0 b [] [] st1 st2 linB prodsB hb hh
              have hkb := symConst?_eq_some h0 hcb
              simp only [evalSym, sb, evalLC_normalizeLinComb, evalProds_reverse, evb, evalLC_nil, evalProds_nil,
                zero_add] at hkb
              simp only [evalLC_nil, evalProds_nil, zero_add] at eva
              simp only [evalLC_pushScaledLin, evalLC_normalizeLinComb, evalProds_pushScaledProds,
                evalProds_reverse, Expression.eval, hkb, ← eva]
              ring
          | none =>
            simp only [hca, hcb, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            set opA := symOperand sa st2
            set opB := symOperand sb opA.2
            have hmonoOpA := (symOperand_mono sa st2).2
            have hmonoOpB := (symOperand_mono sb opA.2).2
            have hhA : ∀ c ∈ opA.2.constraints, Constraint.Holds w c :=
              fun c hc => hh c (hmonoOpB c hc)
            have hh2 : ∀ c ∈ st2.constraints, Constraint.Holds w c :=
              fun c hc => hhA c (hmonoOpA c hc)
            have eva := symExprAcc_eval vm h0 a [] [] st st1 linA prodsA ha
              (fun c hc => hh2 c (hmonoB c hc))
            have evb := symExprAcc_eval vm h0 b [] [] st1 st2 linB prodsB hb hh2
            have evOpA := symOperand_eval sa st2 hhA
            have evOpB := symOperand_eval sb opA.2 hh
            simp only [evalSym, sa, sb, evalLC_normalizeLinComb, evalProds_reverse, eva, evb,
              evalLC_nil, evalProds_nil, zero_add] at evOpA evOpB
            simp only [evalProds_cons, one_mul, Expression.eval, opA, opB, sa, sb, evOpA, evOpB]
            ring

theorem symExpr_eval (vm : VarMap) {w : ℕ → F} (h0 : w 0 = 1)
    (e : Expression F) (st st' : FlattenState F) (s : SymResult F)
    (h : symExpr vm e st = .ok (s, st'))
    (hh : ∀ c ∈ st'.constraints, Constraint.Holds w c) :
    evalSym w s = Expression.eval (envOfWitness vm w) e := by
  unfold symExpr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ha : symExprAcc vm e [] [] st with
  | error err => simp [ha] at h
  | ok r =>
    obtain ⟨lin, prods, st1⟩ := r
    simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hev := symExprAcc_eval vm h0 e [] [] st st1 lin prods ha hh
    simp only [evalSym, evalLC_normalizeLinComb, evalProds_reverse, hev, evalLC_nil, evalProds_nil,
      zero_add]

theorem lowerAssert_mono (vm : VarMap) (e : Expression F) (st st' : FlattenState F)
    (h : lowerAssert vm e st = .ok st') :
    st.nextSignal ≤ st'.nextSignal ∧ ∀ c ∈ st.constraints, c ∈ st'.constraints := by
  unfold lowerAssert at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hs : symExpr vm e st with
  | error err => simp [hs] at h
  | ok r =>
    obtain ⟨s, st1⟩ := r
    simp only [hs] at h
    have h1 := symExpr_mono vm e st st1 s hs
    cases hp : s.prods with
    | nil =>
      simp only [hp, Except.ok.injEq] at h
      subst h
      exact ⟨by rw [addRow_nextSignal]; exact h1.1,
        fun c hc => addRow_constraints_mono _ _ c (h1.2 c hc)⟩
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        exact ⟨by rw [addRow_nextSignal]; exact h1.1,
          fun c hc => addRow_constraints_mono _ _ c (h1.2 c hc)⟩
      | cons p2 ps' =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        have h2 := prodDefRows_mono (splitLastCons p (p2 :: ps')).1 st1
        exact ⟨by rw [addRow_nextSignal]; exact Nat.le_trans h1.1 h2.1,
          fun c hc => addRow_constraints_mono _ _ c (h2.2 c (h1.2 c hc))⟩

theorem lowerAssert_sound (vm : VarMap) {w : ℕ → F} (h0 : w 0 = 1)
    (e : Expression F) (st st' : FlattenState F)
    (h : lowerAssert vm e st = .ok st')
    (hh : ∀ c ∈ st'.constraints, Constraint.Holds w c) :
    Expression.eval (envOfWitness vm w) e = 0 := by
  unfold lowerAssert at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hs : symExpr vm e st with
  | error err => simp [hs] at h
  | ok r =>
    obtain ⟨s, st1⟩ := r
    simp only [hs] at h
    cases hp : s.prods with
    | nil =>
      simp only [hp, Except.ok.injEq] at h
      subst h
      obtain ⟨hrow, hsub⟩ := (holds_addRow_iff h0 _ st1).mp hh
      have ev := symExpr_eval vm h0 e st st1 s hs hsub
      rw [← ev]
      simp only [evalSym, hp, evalProds_nil, add_zero]
      simp only [Constraint.Holds, evalLC_cons, evalLC_nil, h0, mul_one, add_zero] at hrow
      exact hrow
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        obtain ⟨hrow, hsub⟩ := (holds_addRow_iff h0 _ st1).mp hh
        have ev := symExpr_eval vm h0 e st st1 s hs hsub
        rw [← ev, evalSym, hp, evalProds_cons, evalProds_nil, add_zero]
        exact (holds_prodRow w p.1 p.2.1 p.2.2 s.lin).mp hrow
      | cons p2 ps' =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        set sp := splitLastCons p (p2 :: ps')
        set pd := prodDefRows sp.1 st1
        obtain ⟨hrow, hsub⟩ := (holds_addRow_iff h0 _ pd.2).mp hh
        have hsub1 : ∀ c ∈ st1.constraints, Constraint.Holds w c :=
          fun c hc => hsub c ((prodDefRows_mono sp.1 st1).2 c hc)
        have ev := symExpr_eval vm h0 e st st1 s hs hsub1
        have hpd := prodDefRows_eval sp.1 st1 hsub
        have hpr := (holds_prodRow w sp.2.1 sp.2.2.1 sp.2.2.2 (addLinCombs s.lin pd.1)).mp hrow
        rw [evalLC_addLinCombs, hpd] at hpr
        have hsplit : p :: p2 :: ps' = sp.1 ++ [sp.2] := (splitLastCons_eq p (p2 :: ps')).symm
        rw [← ev, evalSym, hp, hsplit, evalProds_append, evalProds_cons, evalProds_nil, add_zero]
        linear_combination hpr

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
    unfold processOps at h
    simp only [bind, Except.bind] at h
    cases hl : lowerAssert vm e st with
    | error err => simp [hl] at h
    | ok st1 =>
      simp only [hl] at h
      exact processOps_ok_mono vm rest st1 cs n h c ((lowerAssert_mono vm e st st1 hl).2 c hc)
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
    unfold processOps at h
    simp only [bind, Except.bind] at h
    cases hl : lowerAssert vm e st with
    | error err => simp [hl] at h
    | ok st1 =>
      simp only [hl] at h
      have ih := processOps_sound vm h0 rest st1 cs n h hh
      refine ⟨fun e' he' => ?_, ?_, ?_⟩
      · simp only [FlatOperation.constraints, List.mem_cons] at he'
        rcases he' with rfl | he'
        · have hsub : ∀ c ∈ st1.constraints, Constraint.Holds w c :=
            fun c hc => hh c (processOps_ok_mono vm rest st1 cs n h c hc)
          exact lowerAssert_sound vm h0 e' st st1 hl hsub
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
    have hwRaw : Sat w allCs.reverse := (sat_dedupConstraints_iff w allCs.reverse).mp hw
    obtain ⟨hc, hl, hi⟩ := processOps_sound plan.vm hwRaw.1 plan.flatOps _ allCs nVars hp
      (fun c hc => hwRaw.2 c (List.mem_reverse.mpr hc))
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

/-- Every signal index appearing in a list of product terms is strictly below `bound`. -/
def ProdsBelow (bound : ℕ) (ps : List (F × LinComb F × LinComb F)) : Prop :=
  ∀ c a b, (c, a, b) ∈ ps → LCBelow bound a ∧ LCBelow bound b

/-- Every signal index appearing in a `SymResult` is strictly below `bound`. -/
def SymBelow (bound : ℕ) (s : SymResult F) : Prop :=
  LCBelow bound s.lin ∧ ProdsBelow bound s.prods

omit [FiniteField F] in
theorem prodsBelow_mono {m n : ℕ} (hmn : m ≤ n) {ps : List (F × LinComb F × LinComb F)}
    (h : ProdsBelow m ps) : ProdsBelow n ps := fun c a b hab =>
  ⟨lcBelow_mono hmn (h c a b hab).1, lcBelow_mono hmn (h c a b hab).2⟩

omit [FiniteField F] in
theorem symBelow_mono {m n : ℕ} (hmn : m ≤ n) {s : SymResult F} (h : SymBelow m s) :
    SymBelow n s := ⟨lcBelow_mono hmn h.1, prodsBelow_mono hmn h.2⟩

omit [FiniteField F] in
theorem prodsBelow_reverse {bound : ℕ} {ps : List (F × LinComb F × LinComb F)}
    (h : ProdsBelow bound ps) : ProdsBelow bound ps.reverse :=
  fun c a b hab => h c a b (List.mem_reverse.mp hab)

theorem lcBelow_coalesceSortedAux {bound : ℕ} :
    ∀ (rest : LinComb F) (curSig : ℕ) (curCoeff : F) (acc : LinComb F),
      curSig < bound → LCBelow bound acc → LCBelow bound rest →
      LCBelow bound (coalesceSortedAux curSig curCoeff acc rest)
  | [], curSig, curCoeff, acc, hcur, hacc, _ => by
    unfold coalesceSortedAux
    split_ifs
    · intro j d hj; exact hacc j d (List.mem_reverse.mp hj)
    · intro j d hj
      rcases List.mem_cons.mp (List.mem_reverse.mp hj) with heq | hmem
      · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact hcur
      · exact hacc j d hmem
  | (i, c) :: rest, curSig, curCoeff, acc, hcur, hacc, hrest => by
    have hi : i < bound := hrest i c (List.mem_cons_self ..)
    have htl : LCBelow bound rest := fun j d hj => hrest j d (List.mem_cons_of_mem _ hj)
    unfold coalesceSortedAux
    split_ifs
    · exact lcBelow_coalesceSortedAux rest curSig (curCoeff + c) acc hcur hacc htl
    · exact lcBelow_coalesceSortedAux rest i c acc hi hacc htl
    · refine lcBelow_coalesceSortedAux rest i c ((curSig, curCoeff) :: acc) hi ?_ htl
      intro j d hj
      rcases List.mem_cons.mp hj with heq | hmem
      · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact hcur
      · exact hacc j d hmem

theorem lcBelow_normalizeLinComb {bound : ℕ} {raw : LinComb F} (h : LCBelow bound raw) :
    LCBelow bound (normalizeLinComb raw) := by
  unfold normalizeLinComb
  have hmem : ∀ p ∈ raw.mergeSort (fun a b => a.1 ≤ b.1), p ∈ raw :=
    fun p hp => (List.mem_mergeSort (l := raw)).mp hp
  cases hs : raw.mergeSort (fun a b => a.1 ≤ b.1) with
  | nil => intro _ _ hm; simp at hm
  | cons hd tl =>
    obtain ⟨i, c⟩ := hd
    apply lcBelow_coalesceSortedAux tl i c []
    · exact h i c (hmem (i, c) (hs ▸ List.mem_cons_self ..))
    · intro _ _ hm; simp at hm
    · intro j d hj; exact h j d (hmem (j, d) (hs ▸ List.mem_cons_of_mem _ hj))

theorem lcBelow_pushScaledLin {bound : ℕ} {k : F} {lc acc : LinComb F}
    (hlc : LCBelow bound lc) (hacc : LCBelow bound acc) :
    LCBelow bound (pushScaledLin k lc acc) := by
  induction lc generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    unfold pushScaledLin at ih ⊢
    simp only [List.foldl_cons]
    apply ih (fun j d hj => hlc j d (List.mem_cons_of_mem _ hj))
    split_ifs
    · exact hacc
    · intro j d hj
      rcases List.mem_cons.mp hj with hEq | htl
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact hlc j c (List.mem_cons_self ..)
      · exact hacc j d htl

theorem prodsBelow_pushScaledProds {bound : ℕ} {k : F}
    {ps acc : List (F × LinComb F × LinComb F)}
    (hps : ProdsBelow bound ps) (hacc : ProdsBelow bound acc) :
    ProdsBelow bound (pushScaledProds k ps acc) := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    obtain ⟨c, x, y⟩ := hd
    unfold pushScaledProds at ih ⊢
    simp only [List.foldl_cons]
    apply ih (fun c' a' b' hm => hps c' a' b' (List.mem_cons_of_mem _ hm))
    split_ifs
    · exact hacc
    · intro c' a' b' hm
      rcases List.mem_cons.mp hm with hEq | htl
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨_, rfl, rfl⟩ := hEq
        exact hps c a' b' (List.mem_cons_self ..)
      · exact hacc c' a' b' htl

theorem evalProds_congr_below {bound : ℕ} {w w' : ℕ → F}
    {ps : List (F × LinComb F × LinComb F)} (hb : ProdsBelow bound ps)
    (h : ∀ i < bound, w i = w' i) : evalProds w ps = evalProds w' ps := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨c, a, b⟩ := hd
    have hhd := hb c a b (List.mem_cons_self ..)
    rw [evalProds_cons, evalProds_cons, evalLC_congr_below hhd.1 h, evalLC_congr_below hhd.2 h,
      ih (fun c' a' b' hm => hb c' a' b' (List.mem_cons_of_mem _ hm))]

theorem evalSym_congr_below {bound : ℕ} {w w' : ℕ → F} {s : SymResult F}
    (hb : SymBelow bound s) (h : ∀ i < bound, w i = w' i) :
    evalSym w s = evalSym w' s := by
  simp only [evalSym, evalLC_congr_below hb.1 h, evalProds_congr_below hb.2 h]

theorem constraintBelow_prodRow {bound : ℕ} {c : F} {a b lin : LinComb F}
    (ha : LCBelow bound a) (hb : LCBelow bound b) (hlin : LCBelow bound lin) :
    ConstraintBelow bound (prodRow c a b lin) := by
  unfold prodRow
  split_ifs
  · exact ⟨ha, hb, lcBelow_scaleLinComb hlin⟩
  · exact ⟨ha, hb, hlin⟩
  · exact ⟨lcBelow_scaleLinComb ha, hb, lcBelow_scaleLinComb hlin⟩

theorem constraintBelow_addRow {bound : ℕ} (h1 : 1 ≤ bound) {row : Constraint F}
    {st : FlattenState F} (hrow : ConstraintBelow bound row)
    (hst : ∀ c ∈ st.constraints, ConstraintBelow bound c) :
    ∀ c ∈ (addRow row st).constraints, ConstraintBelow bound c := by
  have hcons : ∀ c ∈ row :: st.constraints, ConstraintBelow bound c := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hrow
    · exact hst c hc'
  rcases row with ⟨a, b, d⟩
  unfold addRow
  dsimp only
  cases ha : constOf? a with
  | none => exact hcons
  | some va =>
    cases hb : constOf? b with
    | none => exact hcons
    | some vb =>
      cases hd : constOf? d with
      | none => exact hcons
      | some vd =>
        dsimp only
        split_ifs
        · exact hst
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · refine ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, ?_⟩
            intro i k hi
            simp only [List.mem_singleton, Prod.ext_iff] at hi
            obtain ⟨rfl, _⟩ := hi
            omega
          · exact hst c hc'

theorem prodDefRows_complete :
    ∀ (ps : List (F × LinComb F × LinComb F)) (st : FlattenState F),
      ProdsBelow st.nextSignal ps →
      (∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c) →
      ∀ (w : ℕ → F),
        (∀ c ∈ st.constraints, Constraint.Holds w c) →
        LCBelow (prodDefRows ps st).2.nextSignal (prodDefRows ps st).1 ∧
        (∀ c ∈ (prodDefRows ps st).2.constraints,
          ConstraintBelow (prodDefRows ps st).2.nextSignal c) ∧
        ∃ w' : ℕ → F,
          (∀ i < st.nextSignal, w' i = w i) ∧
          (∀ c ∈ (prodDefRows ps st).2.constraints, Constraint.Holds w' c) ∧
          evalLC w' (prodDefRows ps st).1 = evalProds w ps
  | [], st, _, hcb, w, hh => ⟨fun _ _ h => by simp [prodDefRows] at h, hcb, w, fun _ _ => rfl, hh, rfl⟩
  | (c, a, b) :: ps, st, hpb, hcb, w, hh => by
    simp only [prodDefRows]
    set k := st.nextSignal
    set st1 : FlattenState F := { nextSignal := k + 1, constraints := defRow c a b k :: st.constraints }
    have hhd := hpb c a b (List.mem_cons_self ..)
    have htl : ProdsBelow (k + 1) ps :=
      prodsBelow_mono (Nat.le_succ k) (fun c' a' b' hm => hpb c' a' b' (List.mem_cons_of_mem _ hm))
    have hkBelow : LCBelow (k + 1) [(k, (1 : F))] := fun j _ hj => by
      simp only [List.mem_singleton, Prod.ext_iff] at hj
      obtain ⟨rfl, _⟩ := hj; omega
    have hcb1 : ∀ con ∈ st1.constraints, ConstraintBelow (k + 1) con := by
      intro con hcon
      rcases List.mem_cons.mp hcon with rfl | hcon'
      · exact ⟨lcBelow_scaleLinComb (lcBelow_mono (Nat.le_succ k) hhd.1),
          lcBelow_mono (Nat.le_succ k) hhd.2, hkBelow⟩
      · exact constraintBelow_mono (Nat.le_succ k) (hcb con hcon')
    let w1 : ℕ → F := fun i => if i = k then c * (evalLC w a * evalLC w b) else w i
    have hag1 : ∀ i < k, w1 i = w i := fun i hi => by
      simp only [w1, Nat.ne_of_lt hi, ↓reduceIte]
    have hh1 : ∀ con ∈ st1.constraints, Constraint.Holds w1 con := by
      intro con hcon
      rcases List.mem_cons.mp hcon with rfl | hcon'
      · rw [holds_defRow, evalLC_congr_below hhd.1 hag1, evalLC_congr_below hhd.2 hag1]
        simp [w1]
      · exact (holds_congr_below (hcb con hcon') hag1).mpr (hh con hcon')
    obtain ⟨hlc2, hcb2, w2, hag2, hh2, ev2⟩ := prodDefRows_complete ps st1 htl hcb1 w1 hh1
    have hmono := (prodDefRows_mono ps st1).1
    refine ⟨?_, hcb2, w2, ?_, hh2, ?_⟩
    · intro i coeff hi
      rcases List.mem_cons.mp hi with hEq | htl'
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hmono
      · exact hlc2 i coeff htl'
    · intro i hi
      exact (hag2 i (Nat.lt_succ_of_lt hi)).trans (hag1 i hi)
    · rw [evalLC_cons, one_mul, hag2 k (Nat.lt_succ_self k), ev2, evalProds_cons]
      have hpsCongr : evalProds w1 ps = evalProds w ps :=
        evalProds_congr_below (fun c' a' b' hm => hpb c' a' b' (List.mem_cons_of_mem _ hm)) hag1
      rw [hpsCongr]
      simp [w1]

theorem symOperand_complete (s : SymResult F) (st : FlattenState F)
    (hsb : SymBelow st.nextSignal s)
    (hcb : ∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c)
    (w : ℕ → F) (hh : ∀ c ∈ st.constraints, Constraint.Holds w c) :
    LCBelow (symOperand s st).2.nextSignal (symOperand s st).1 ∧
    (∀ c ∈ (symOperand s st).2.constraints,
      ConstraintBelow (symOperand s st).2.nextSignal c) ∧
    ∃ w' : ℕ → F,
      (∀ i < st.nextSignal, w' i = w i) ∧
      (∀ c ∈ (symOperand s st).2.constraints, Constraint.Holds w' c) ∧
      evalLC w' (symOperand s st).1 = evalSym w s := by
  unfold symOperand
  cases hp : s.prods with
  | nil =>
    exact ⟨hsb.1, hcb, w, fun _ _ => rfl, hh, by simp [evalSym, hp]⟩
  | cons p ps =>
    dsimp only
    set sp := splitLastCons p ps
    have hsplit : p :: ps = sp.1 ++ [sp.2] := (splitLastCons_eq p ps).symm
    have hpbInit : ProdsBelow st.nextSignal sp.1 := fun c' a' b' hm =>
      hsb.2 c' a' b' (by rw [hp, hsplit]; exact List.mem_append_left _ hm)
    have hpbLast : LCBelow st.nextSignal sp.2.2.1 ∧ LCBelow st.nextSignal sp.2.2.2 :=
      hsb.2 sp.2.1 sp.2.2.1 sp.2.2.2 (by rw [hp, hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨haccBelow, hcb1, w1, hag1, hh1, ev1⟩ := prodDefRows_complete sp.1 st hpbInit hcb w hh
    set st1 := (prodDefRows sp.1 st).2
    set acc := (prodDefRows sp.1 st).1
    have hmono1 : st.nextSignal ≤ st1.nextSignal := (prodDefRows_mono sp.1 st).1
    set k := st1.nextSignal
    let w2 : ℕ → F := fun i =>
      if i = k then evalLC w1 (addLinCombs s.lin acc) +
        sp.2.1 * (evalLC w1 sp.2.2.1 * evalLC w1 sp.2.2.2)
      else w1 i
    have hag2 : ∀ i < k, w2 i = w1 i := fun i hi => by
      simp only [w2, Nat.ne_of_lt hi, ↓reduceIte]
    have hkBelow : LCBelow (k + 1) [(k, (1 : F))] := fun j _ hj => by
      simp only [List.mem_singleton, Prod.ext_iff] at hj
      obtain ⟨rfl, _⟩ := hj; omega
    have hlinAcc : LCBelow k (addLinCombs s.lin acc) :=
      lcBelow_addLinCombs (lcBelow_mono hmono1 hsb.1) haccBelow
    have hlastA : LCBelow k sp.2.2.1 := lcBelow_mono hmono1 hpbLast.1
    have hlastB : LCBelow k sp.2.2.2 := lcBelow_mono hmono1 hpbLast.2
    refine ⟨hkBelow, ?_, w2, ?_, ?_, ?_⟩
    · intro con hcon
      rcases List.mem_cons.mp hcon with rfl | hcon'
      · exact ⟨lcBelow_scaleLinComb (lcBelow_mono (Nat.le_succ k) hlastA),
          lcBelow_mono (Nat.le_succ k) hlastB,
          lcBelow_addLinCombs hkBelow (lcBelow_scaleLinComb (lcBelow_mono (Nat.le_succ k) hlinAcc))⟩
      · exact constraintBelow_mono (Nat.le_succ k) (hcb1 con hcon')
    · intro i hi
      exact (hag2 i (Nat.lt_of_lt_of_le hi hmono1)).trans (hag1 i hi)
    · intro con hcon
      rcases List.mem_cons.mp hcon with rfl | hcon'
      · rw [holds_absorbingDefRow, evalLC_congr_below hlinAcc hag2,
          evalLC_congr_below hlastA hag2, evalLC_congr_below hlastB hag2]
        simp [w2]
      · exact (holds_congr_below (hcb1 con hcon') hag2).mpr (hh1 con hcon')
    · simp only [evalLC_cons, evalLC_nil, one_mul, add_zero, w2, ↓reduceIte,
        evalLC_addLinCombs, evalLC_congr_below hsb.1 hag1, ev1,
        evalLC_congr_below hpbLast.1 hag1, evalLC_congr_below hpbLast.2 hag1,
        evalSym, hp, hsplit, evalProds_append, evalProds_cons, evalProds_nil]
      ring

theorem symExprAcc_complete (vm : VarMap) (env : Environment F) (base : ℕ)
    (hbase : 1 ≤ base)
    (hsigLt : ∀ v sig, signalOfVar vm v = .ok sig → sig < base) :
    ∀ (e : Expression F) (accLin : LinComb F) (accProds : List (F × LinComb F × LinComb F))
      (st st' : FlattenState F) (lin' : LinComb F) (prods' : List (F × LinComb F × LinComb F)),
      symExprAcc vm e accLin accProds st = .ok (lin', prods', st') →
      base ≤ st.nextSignal →
      LCBelow st.nextSignal accLin →
      ProdsBelow st.nextSignal accProds →
      (∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c) →
      ∀ (w : ℕ → F),
        w 0 = 1 →
        (∀ v sig, signalOfVar vm v = .ok sig → w sig = env.get v) →
        (∀ c ∈ st.constraints, Constraint.Holds w c) →
        LCBelow st'.nextSignal lin' ∧
        ProdsBelow st'.nextSignal prods' ∧
        (∀ c ∈ st'.constraints, ConstraintBelow st'.nextSignal c) ∧
        ∃ w' : ℕ → F,
          (∀ i < st.nextSignal, w' i = w i) ∧
          (∀ c ∈ st'.constraints, Constraint.Holds w' c) ∧
          evalLC w' lin' + evalProds w' prods' =
            evalLC w accLin + evalProds w accProds + Expression.eval env e
  | var i, accLin, accProds, st, st', lin', prods', h, hbaseSt, hlinB, hprodsB, hcb, w, _, hvar, hhold => by
    unfold symExprAcc at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hs : signalOfVar vm i.index with
    | error err => simp [hs] at h
    | ok sig =>
      simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, hprodsB, hcb, w, fun _ _ => rfl, hhold, ?_⟩
      · intro j c hj
        rcases List.mem_cons.mp hj with hEq | htl
        · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
          exact Nat.lt_of_lt_of_le (hsigLt i.index j hs) hbaseSt
        · exact hlinB j c htl
      · simp only [evalLC_cons, one_mul, Expression.eval, hvar i.index sig hs]
        ring
  | Expression.const k, accLin, accProds, st, st', lin', prods', h, hbaseSt, hlinB, hprodsB, hcb, w, h0, _, hhold => by
    simp only [symExprAcc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    split_ifs with hk
    · subst hk
      exact ⟨hlinB, hprodsB, hcb, w, fun _ _ => rfl, hhold, by simp [Expression.eval]⟩
    · refine ⟨?_, hprodsB, hcb, w, fun _ _ => rfl, hhold, ?_⟩
      · intro j c hj
        rcases List.mem_cons.mp hj with hEq | htl
        · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
          omega
        · exact hlinB j c htl
      · simp only [evalLC_cons, h0, mul_one, Expression.eval]
        ring
  | add a b, accLin, accProds, st, st', lin', prods', h, hbaseSt, hlinB, hprodsB, hcb, w, h0, hvar, hhold => by
    unfold symExprAcc at h
    simp only [bind, Except.bind] at h
    cases ha : symExprAcc vm a accLin accProds st with
    | error err => simp [ha] at h
    | ok ra =>
      obtain ⟨lin1, prods1, st1⟩ := ra
      simp only [ha] at h
      have hmonoA := (symExprAcc_mono vm a accLin accProds st st1 lin1 prods1 ha).1
      obtain ⟨hlin1, hprods1, hcba, w1, hag1, hh1, eva⟩ :=
        symExprAcc_complete vm env base hbase hsigLt a accLin accProds st st1 lin1 prods1 ha
          hbaseSt hlinB hprodsB hcb w h0 hvar hhold
      have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
      have hvar1 : ∀ v sig, signalOfVar vm v = .ok sig → w1 sig = env.get v := fun v sig hs =>
        (hag1 sig (Nat.lt_of_lt_of_le (hsigLt v sig hs) hbaseSt)).trans (hvar v sig hs)
      obtain ⟨hlin2, hprods2, hcbb, w2, hag2, hh2, evb⟩ :=
        symExprAcc_complete vm env base hbase hsigLt b lin1 prods1 st1 st' lin' prods' h
          (Nat.le_trans hbaseSt hmonoA) hlin1 hprods1 hcba w1 h0_1 hvar1 hh1
      refine ⟨hlin2, hprods2, hcbb, w2, fun i hi => (hag2 i (Nat.lt_of_lt_of_le hi hmonoA)).trans (hag1 i hi), hh2, ?_⟩
      simp only [Expression.eval]
      rw [evb, eva]
      ring
  | mul a b, accLin, accProds, st, st', lin', prods', h, hbaseSt, hlinB, hprodsB, hcb, w, h0, hvar, hhold => by
    unfold symExprAcc at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases ha : symExprAcc vm a [] [] st with
    | error err => simp [ha] at h
    | ok ra =>
      obtain ⟨linA, prodsA, st1⟩ := ra
      simp only [ha] at h
      cases hb : symExprAcc vm b [] [] st1 with
      | error err => simp [hb] at h
      | ok rb =>
        obtain ⟨linB, prodsB, st2⟩ := rb
        simp only [hb] at h
        have hmonoA := (symExprAcc_mono vm a [] [] st st1 linA prodsA ha).1
        have hmonoB := (symExprAcc_mono vm b [] [] st1 st2 linB prodsB hb).1
        have hnilL : ∀ n, LCBelow n ([] : LinComb F) := fun _ _ _ hm => by simp at hm
        have hnilP : ∀ n, ProdsBelow n ([] : List (F × LinComb F × LinComb F)) :=
          fun _ _ _ _ hm => by simp at hm
        obtain ⟨hlinA, hprodsA, hcba, w1, hag1, hh1, eva⟩ :=
          symExprAcc_complete vm env base hbase hsigLt a [] [] st st1 linA prodsA ha
            hbaseSt (hnilL _) (hnilP _) hcb w h0 hvar hhold
        have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
        have hvar1 : ∀ v sig, signalOfVar vm v = .ok sig → w1 sig = env.get v := fun v sig hs =>
          (hag1 sig (Nat.lt_of_lt_of_le (hsigLt v sig hs) hbaseSt)).trans (hvar v sig hs)
        obtain ⟨hlinB', hprodsB', hcbb, w2, hag2, hh2, evb⟩ :=
          symExprAcc_complete vm env base hbase hsigLt b [] [] st1 st2 linB prodsB hb
            (Nat.le_trans hbaseSt hmonoA) (hnilL _) (hnilP _) hcba w1 h0_1 hvar1 hh1
        have h0_2 : w2 0 = 1 := (hag2 0 (by omega)).trans h0_1
        set sa : SymResult F := ⟨normalizeLinComb linA, prodsA.reverse⟩
        set sb : SymResult F := ⟨normalizeLinComb linB, prodsB.reverse⟩
        have hsba : SymBelow st1.nextSignal sa := ⟨lcBelow_normalizeLinComb hlinA, prodsBelow_reverse hprodsA⟩
        have hsbb : SymBelow st2.nextSignal sb := ⟨lcBelow_normalizeLinComb hlinB', prodsBelow_reverse hprodsB'⟩
        have hsba2 : SymBelow st2.nextSignal sa := symBelow_mono hmonoB hsba
        have evaSym : evalSym w1 sa = Expression.eval env a := by
          simp only [evalSym, sa, evalLC_normalizeLinComb, evalProds_reverse, eva, evalLC_nil,
            evalProds_nil, zero_add]
        have eva2 : evalSym w2 sa = Expression.eval env a :=
          (evalSym_congr_below hsba hag2).trans evaSym
        have evbSym : evalSym w2 sb = Expression.eval env b := by
          simp only [evalSym, sb, evalLC_normalizeLinComb, evalProds_reverse, evb, evalLC_nil,
            evalProds_nil, zero_add]
        have hag12 : ∀ i < st.nextSignal, w2 i = w i := fun i hi =>
          (hag2 i (Nat.lt_of_lt_of_le hi hmonoA)).trans (hag1 i hi)
        have haccLin2 : LCBelow st2.nextSignal accLin :=
          lcBelow_mono (Nat.le_trans hmonoA hmonoB) hlinB
        have haccProds2 : ProdsBelow st2.nextSignal accProds :=
          prodsBelow_mono (Nat.le_trans hmonoA hmonoB) hprodsB
        have hevAccLin2 : evalLC w2 accLin = evalLC w accLin := evalLC_congr_below hlinB hag12
        have hevAccProds2 : evalProds w2 accProds = evalProds w accProds :=
          evalProds_congr_below hprodsB hag12
        cases hca : symConst? sa with
        | some ca =>
          simp only [hca] at h
          have hka := symConst?_eq_some h0_2 hca
          split_ifs at h with h0a
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [h0a] at hka
            refine ⟨haccLin2, haccProds2, hcbb, w2, hag12, hh2, ?_⟩
            rw [hevAccLin2, hevAccProds2]
            simp only [Expression.eval, ← eva2, hka, zero_mul, add_zero]
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨lcBelow_pushScaledLin hsbb.1 haccLin2,
              prodsBelow_pushScaledProds hsbb.2 haccProds2, hcbb, w2, hag12, hh2, ?_⟩
            simp only [Expression.eval]
            rw [← eva2, hka, ← evbSym]
            simp only [evalLC_pushScaledLin, evalProds_pushScaledProds,
              hevAccLin2, hevAccProds2, evalSym, sb]
            ring
        | none =>
          cases hcb' : symConst? sb with
          | some cb =>
            simp only [hca, hcb'] at h
            have hkb := symConst?_eq_some h0_2 hcb'
            split_ifs at h with h0b
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              rw [h0b] at hkb
              refine ⟨haccLin2, haccProds2, hcbb, w2, hag12, hh2, ?_⟩
              rw [hevAccLin2, hevAccProds2]
              simp only [Expression.eval, ← evbSym, hkb, mul_zero, add_zero]
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨lcBelow_pushScaledLin hsba2.1 haccLin2,
                prodsBelow_pushScaledProds hsba2.2 haccProds2, hcbb, w2, hag12, hh2, ?_⟩
              simp only [Expression.eval]
              rw [← evbSym, hkb, ← eva2]
              simp only [evalLC_pushScaledLin, evalProds_pushScaledProds,
                hevAccLin2, hevAccProds2, evalSym, sa]
              ring
          | none =>
            simp only [hca, hcb', Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            set opA := symOperand sa st2
            set opB := symOperand sb opA.2
            have hmonoOpA : st2.nextSignal ≤ opA.2.nextSignal := (symOperand_mono sa st2).1
            have hmonoOpB : opA.2.nextSignal ≤ opB.2.nextSignal := (symOperand_mono sb opA.2).1
            obtain ⟨hlaBelow, hcb3, w3, hag3, hh3, evOpA⟩ :=
              symOperand_complete sa st2 hsba2 hcbb w2 hh2
            have hsbb3 : SymBelow opA.2.nextSignal sb := symBelow_mono hmonoOpA hsbb
            obtain ⟨hlbBelow, hcb4, w4, hag4, hh4, evOpB⟩ :=
              symOperand_complete sb opA.2 hsbb3 hcb3 w3 hh3
            have hag14 : ∀ i < st.nextSignal, w4 i = w i := fun i hi =>
              (hag4 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hmonoA) hmonoB) hmonoOpA)).trans
                ((hag3 i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hmonoA) hmonoB)).trans (hag12 i hi))
            refine ⟨lcBelow_mono (Nat.le_trans hmonoOpA hmonoOpB) haccLin2, ?_, hcb4, w4, hag14, hh4, ?_⟩
            · intro c x y hm
              rcases List.mem_cons.mp hm with hEq | htl
              · simp only [Prod.mk.injEq] at hEq
                obtain ⟨_, rfl, rfl⟩ := hEq
                exact ⟨lcBelow_mono hmonoOpB hlaBelow, hlbBelow⟩
              · exact prodsBelow_mono (Nat.le_trans hmonoOpA hmonoOpB) haccProds2 c x y htl
            · have evOpA4 : evalLC w4 opA.1 = Expression.eval env a := by
                rw [evalLC_congr_below hlaBelow hag4, evOpA, eva2]
              have evOpB4 : evalLC w4 opB.1 = Expression.eval env b := by
                rw [evOpB, evalSym_congr_below hsbb hag3, evbSym]
              rw [evalLC_congr_below hlinB hag14, evalProds_cons, evalProds_congr_below hprodsB hag14,
                one_mul, evOpA4, evOpB4]
              simp only [Expression.eval]
              ring

theorem symExpr_complete (vm : VarMap) (env : Environment F) (base : ℕ)
    (hbase : 1 ≤ base)
    (hsigLt : ∀ v sig, signalOfVar vm v = .ok sig → sig < base)
    (e : Expression F) (st st' : FlattenState F) (s : SymResult F)
    (h : symExpr vm e st = .ok (s, st'))
    (hbaseSt : base ≤ st.nextSignal)
    (hcb : ∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c)
    (w : ℕ → F) (h0 : w 0 = 1)
    (hvar : ∀ v sig, signalOfVar vm v = .ok sig → w sig = env.get v)
    (hhold : ∀ c ∈ st.constraints, Constraint.Holds w c) :
    SymBelow st'.nextSignal s ∧
    (∀ c ∈ st'.constraints, ConstraintBelow st'.nextSignal c) ∧
    ∃ w' : ℕ → F,
      (∀ i < st.nextSignal, w' i = w i) ∧
      (∀ c ∈ st'.constraints, Constraint.Holds w' c) ∧
      evalSym w' s = Expression.eval env e := by
  unfold symExpr at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ha : symExprAcc vm e [] [] st with
  | error err => simp [ha] at h
  | ok r =>
    obtain ⟨lin, prods, st1⟩ := r
    simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlin, hprods, hcb', w', hag, hh', hev⟩ :=
      symExprAcc_complete vm env base hbase hsigLt e [] [] st st1 lin prods ha
        hbaseSt (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) hcb w h0 hvar hhold
    refine ⟨⟨lcBelow_normalizeLinComb hlin, prodsBelow_reverse hprods⟩, hcb', w', hag, hh', ?_⟩
    simp only [evalSym, evalLC_normalizeLinComb, evalProds_reverse, hev, evalLC_nil, evalProds_nil, zero_add]

theorem lowerAssert_complete (vm : VarMap) (env : Environment F) (base : ℕ)
    (hbase : 1 ≤ base)
    (hsigLt : ∀ v sig, signalOfVar vm v = .ok sig → sig < base)
    (e : Expression F) (st st' : FlattenState F)
    (h : lowerAssert vm e st = .ok st')
    (hbaseSt : base ≤ st.nextSignal)
    (hcb : ∀ c ∈ st.constraints, ConstraintBelow st.nextSignal c)
    (he0 : Expression.eval env e = 0)
    (w : ℕ → F) (h0 : w 0 = 1)
    (hvar : ∀ v sig, signalOfVar vm v = .ok sig → w sig = env.get v)
    (hh : ∀ c ∈ st.constraints, Constraint.Holds w c) :
    (∀ c ∈ st'.constraints, ConstraintBelow st'.nextSignal c) ∧
    ∃ w' : ℕ → F,
      (∀ i < st.nextSignal, w' i = w i) ∧
      (∀ c ∈ st'.constraints, Constraint.Holds w' c) := by
  unfold lowerAssert at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hs : symExpr vm e st with
  | error err => simp [hs] at h
  | ok r =>
    obtain ⟨s, st1⟩ := r
    simp only [hs] at h
    have hmono1 := (symExpr_mono vm e st st1 s hs).1
    obtain ⟨hsb, hcb1, w1, hag1, hh1, ev1⟩ :=
      symExpr_complete vm env base hbase hsigLt e st st1 s hs hbaseSt hcb w h0 hvar hh
    have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
    have h1_st1 : 1 ≤ st1.nextSignal := by omega
    cases hp : s.prods with
    | nil =>
      simp only [hp, Except.ok.injEq] at h
      subst h
      have hcbRow : ConstraintBelow st1.nextSignal (s.lin, [(0, (1 : F))], []) := by
        refine ⟨hsb.1, ?_, fun _ _ hm => by simp at hm⟩
        intro i c hi
        simp only [List.mem_singleton, Prod.ext_iff] at hi
        obtain ⟨rfl, _⟩ := hi; omega
      have hrow : Constraint.Holds w1 (s.lin, [(0, (1 : F))], []) := by
        simp only [evalSym, hp, evalProds_nil, add_zero, he0] at ev1
        simp only [Constraint.Holds, ev1, evalLC_cons, evalLC_nil, h0_1, mul_one, add_zero]
      refine ⟨by rw [addRow_nextSignal]; exact constraintBelow_addRow h1_st1 hcbRow hcb1,
        w1, hag1, (holds_addRow_iff h0_1 _ st1).mpr ⟨hrow, hh1⟩⟩
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        have hpB := hsb.2 p.1 p.2.1 p.2.2 (by rw [hp]; exact List.mem_cons_self ..)
        have hcbRow : ConstraintBelow st1.nextSignal (prodRow p.1 p.2.1 p.2.2 s.lin) :=
          constraintBelow_prodRow hpB.1 hpB.2 hsb.1
        have hrow : Constraint.Holds w1 (prodRow p.1 p.2.1 p.2.2 s.lin) := by
          rw [holds_prodRow]
          simp only [evalSym, hp, evalProds_cons, evalProds_nil, add_zero, he0] at ev1
          exact ev1
        refine ⟨by rw [addRow_nextSignal]; exact constraintBelow_addRow h1_st1 hcbRow hcb1,
          w1, hag1, (holds_addRow_iff h0_1 _ st1).mpr ⟨hrow, hh1⟩⟩
      | cons p2 ps' =>
        simp only [hp, Except.ok.injEq] at h
        subst h
        set sp := splitLastCons p (p2 :: ps')
        have hsplit : p :: p2 :: ps' = sp.1 ++ [sp.2] := (splitLastCons_eq p (p2 :: ps')).symm
        have hpbInit : ProdsBelow st1.nextSignal sp.1 := fun c' a' b' hm =>
          hsb.2 c' a' b' (by rw [hp, hsplit]; exact List.mem_append_left _ hm)
        have hpbLast : LCBelow st1.nextSignal sp.2.2.1 ∧ LCBelow st1.nextSignal sp.2.2.2 :=
          hsb.2 sp.2.1 sp.2.2.1 sp.2.2.2 (by rw [hp, hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
        obtain ⟨haccBelow, hcb2, w2, hag2, hh2, ev2⟩ := prodDefRows_complete sp.1 st1 hpbInit hcb1 w1 hh1
        set st2 := (prodDefRows sp.1 st1).2
        set acc := (prodDefRows sp.1 st1).1
        have hmono2 : st1.nextSignal ≤ st2.nextSignal := (prodDefRows_mono sp.1 st1).1
        have h0_2 : w2 0 = 1 := (hag2 0 (by omega)).trans h0_1
        have h1_st2 : 1 ≤ st2.nextSignal := by omega
        have hcbRow : ConstraintBelow st2.nextSignal
            (prodRow sp.2.1 sp.2.2.1 sp.2.2.2 (addLinCombs s.lin acc)) :=
          constraintBelow_prodRow (lcBelow_mono hmono2 hpbLast.1) (lcBelow_mono hmono2 hpbLast.2)
            (lcBelow_addLinCombs (lcBelow_mono hmono2 hsb.1) haccBelow)
        have hrow : Constraint.Holds w2 (prodRow sp.2.1 sp.2.2.1 sp.2.2.2 (addLinCombs s.lin acc)) := by
          rw [holds_prodRow, evalLC_addLinCombs, evalLC_congr_below hsb.1 hag2, ev2,
            evalLC_congr_below hpbLast.1 hag2, evalLC_congr_below hpbLast.2 hag2]
          simp only [evalSym, hp, hsplit, evalProds_append, evalProds_cons, evalProds_nil,
            add_zero, he0] at ev1
          linear_combination ev1
        refine ⟨by rw [addRow_nextSignal]; exact constraintBelow_addRow h1_st2 hcbRow hcb2,
          w2, fun i hi => (hag2 i (Nat.lt_of_lt_of_le hi hmono1)).trans (hag1 i hi),
          (holds_addRow_iff h0_2 _ st2).mpr ⟨hrow, hh2⟩⟩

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
    unfold processOps at h
    simp only [bind, Except.bind] at h
    cases hl : lowerAssert vm e st with
    | error err => simp [hl] at h
    | ok st1 =>
      simp only [hl] at h
      have hmono := (lowerAssert_mono vm e st st1 hl).1
      have he0 : Expression.eval env e = 0 := hcons e (List.mem_cons_self ..)
      obtain ⟨hcb1, w1, hag1, hh1⟩ :=
        lowerAssert_complete vm env base hbase hsigLt e st st1 hl hbaseSt hcb he0 w h0 hvar hhold
      have h0_1 : w1 0 = 1 := (hag1 0 (by omega)).trans h0
      have hvar1 : ∀ v sig, signalOfVar vm v = .ok sig → w1 sig = env.get v := fun v sig hs =>
        (hag1 sig (Nat.lt_of_lt_of_le (hsigLt v sig hs) hbaseSt)).trans (hvar v sig hs)
      obtain ⟨w2, hag2, hh2⟩ :=
        processOps_complete vm env base hbase hsigLt rest st1 cs n h
          (Nat.le_trans hbaseSt hmono) hcb1
          (fun e' he' => hcons e' (List.mem_cons_of_mem _ he')) w1 h0_1 hvar1 hh1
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
    have hSatRaw : Sat w' allCs.reverse :=
      ⟨(hag 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hbaseGe1)).trans hw0_0,
        fun c hc => hh c (List.mem_reverse.mp hc)⟩
    refine ⟨w', (sat_dedupConstraints_iff w' allCs.reverse).mpr hSatRaw, ?_⟩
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
        simp only [hidxEq]
        exact hstep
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
          simp only [hidxEq]
          exact hstep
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
    (hA : top.PublicAssumptions (readSignals PubInput w (1 + size Output)))
    (hOpt : opts.optLevel = .O0 := by rfl) :
    cc.fieldPrime = p ∧
    cc.nOutputs = size Output ∧
    cc.nPubInputs = size PubInput ∧
    cc.nPrvInputs = size PrvInput ∧
    top.Spec
      (readSignals PubInput w (1 + size Output))
      (readSignals PrvInput w (1 + size Output + size PubInput))
      (readSignals Output w 1) := by
  unfold TopLevelCircuit.toR1CS at h
  rw [hOpt] at h
  simp only [bind, Except.bind] at h
  cases hplan : top.preparePlan opts with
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
      have hkOut : k < outExprs.length := by
        simp only [outExprs, Vector.length_toList]
        exact hk
      have hgetOut := (hresSpec.2 hflatHold).2.2 k hkOut
      simp only [List.length_nil, Nat.zero_add] at hgetOut
      have hkVar : k < plan.vm.outputVars.length := by
        rw [houtVarsEq, hresLen]
        exact hk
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
Given a `TopLevelCircuit` compiled at `.O0` to `cc` and any R1CS `cs'` proved `RenumberEquisat` to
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
    (hA : top.PublicAssumptions (readSignals PubInput w' (1 + size Output)))
    (hOpt : opts.optLevel = .O0 := by rfl) :
    ∃ prv : PrvInput (F p),
      top.Spec (readSignals PubInput w' (1 + size Output)) prv (readSignals Output w' 1) := by
  obtain ⟨w, hagree, hw⟩ := heq.backward w' hw'
  have hmeta : cc.nOutputs = size Output ∧ cc.nPubInputs = size PubInput := by
    unfold TopLevelCircuit.toR1CS at h
    rw [hOpt] at h
    simp only [bind, Except.bind] at h
    cases hplan : top.preparePlan opts with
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
  obtain ⟨_, _, _, _, hspec⟩ := TopLevelCircuit.soundness_r1cs top h hw hA' hOpt
  rw [hpubEq, houtEq] at hspec
  exact ⟨readSignals PrvInput w (1 + size Output + size PubInput), hspec⟩

/-- **Optimization + wire-compaction equisatisfiability for `compileConstraintsFromPlan`**:
compiling a plan with any `optLevel : OptLevel` produces constraints that are
`RenumberEquisat` (on public signals `0 .. nOutputs + nPubInputs`) to the unoptimized `.O0`
constraints, with identical header metadata (`fieldPrime`, `nOutputs`, `nPubInputs`, `nPrvInputs`). -/
theorem compileConstraintsFromPlan_opt_equisat
    {plan : CircuitPlan (F p)} {optLevel : OptLevel} {cc : CompiledConstraints (F p)}
    (h : compileConstraintsFromPlan plan optLevel = .ok cc) :
    ∃ cc0 : CompiledConstraints (F p),
      compileConstraintsFromPlan plan .O0 = .ok cc0 ∧
      cc.fieldPrime = cc0.fieldPrime ∧
      cc.nOutputs = cc0.nOutputs ∧
      cc.nPubInputs = cc0.nPubInputs ∧
      cc.nPrvInputs = cc0.nPrvInputs ∧
      RenumberEquisat (fun s => s ≤ cc0.nOutputs + cc0.nPubInputs) cc0.constraints cc.constraints := by
  unfold compileConstraintsFromPlan at h ⊢
  simp only [bind, Except.bind, pure, Except.pure] at h ⊢
  cases hp : processOps plan.vm plan.flatOps
      { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } with
  | error e => simp [hp] at h
  | ok r =>
    simp only [hp] at h ⊢
    cases optLevel with
    | O0 =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, (Equisat.refl _ _).toRenumberEquisat⟩
    | O1 =>
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact (optimizeConstraints_equisat .O1 (plan.vm.numOutputs + plan.numPubInputs)
        (dedupConstraints r.1.reverse)
        (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs)).toRenumberEquisat.trans
        (compactWires_equisat (plan.vm.numOutputs + plan.numPubInputs)
          (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs) (by omega) _)
    | O2 =>
      simp only [Except.ok.injEq] at h
      subst h
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact (optimizeConstraints_equisat .O2 (plan.vm.numOutputs + plan.numPubInputs)
        (dedupConstraints r.1.reverse)
        (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs)).toRenumberEquisat.trans
        (compactWires_equisat (plan.vm.numOutputs + plan.numPubInputs)
          (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs) (by omega) _)

/-- **WASM compacted witness-pullback theorem**: for any witness `w` satisfying the
unoptimized `.O0` constraints `cc0.constraints`, pulling back `w` through the exported
`wireToLabel` table (which is exactly what WASM `$getWitness(i)` reads: `signal[wireToLabel[i]]`)
satisfies the compacted optimized constraints `cc.constraints` and preserves the full
public + private prefix `0 .. nOutputs + nPubInputs + nPrvInputs`. -/
theorem compileConstraintsFromPlan_opt_forward_witness
    {plan : CircuitPlan (F p)} {optLevel : OptLevel} {cc cc0 : CompiledConstraints (F p)}
    (h : compileConstraintsFromPlan plan optLevel = .ok cc)
    (h0 : compileConstraintsFromPlan plan .O0 = .ok cc0)
    {w : ℕ → F p} (hw : Sat w cc0.constraints) :
    let pull : ℕ → F p := match cc.wireToLabel with
      | some tbl => fun i => w (tbl.getD i i)
      | none => w
    (∀ i ≤ cc.nOutputs + cc.nPubInputs + cc.nPrvInputs, pull i = w i) ∧
    Sat pull cc.constraints := by
  unfold compileConstraintsFromPlan at h h0
  simp only [bind, Except.bind, pure, Except.pure] at h h0
  cases hp : processOps plan.vm plan.flatOps
      { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } with
  | error e => simp [hp] at h
  | ok r =>
    simp only [hp, Except.ok.injEq] at h0
    subst h0
    simp only [hp] at h
    cases optLevel with
    | O0 =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨fun _ _ => rfl, hw⟩
    | O1 =>
      simp only [Except.ok.injEq] at h
      subst h
      have hopt := (optimizeConstraints_equisat .O1 (plan.vm.numOutputs + plan.numPubInputs)
        (dedupConstraints r.1.reverse)
        (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs)).forward w hw
      refine ⟨fun i hi => ?_, compactWires_forward_witness _ _ hopt⟩
      have hpref := compactWires_prefix_id (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs)
        (optimizeConstraints .O1 (plan.vm.numOutputs + plan.numPubInputs) (dedupConstraints r.1.reverse)
          (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs))
        hi
      dsimp only
      rw [hpref]
    | O2 =>
      simp only [Except.ok.injEq] at h
      subst h
      have hopt := (optimizeConstraints_equisat .O2 (plan.vm.numOutputs + plan.numPubInputs)
        (dedupConstraints r.1.reverse)
        (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs)).forward w hw
      refine ⟨fun i hi => ?_, compactWires_forward_witness _ _ hopt⟩
      have hpref := compactWires_prefix_id (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs)
        (optimizeConstraints .O2 (plan.vm.numOutputs + plan.numPubInputs) (dedupConstraints r.1.reverse)
          (plan.vm.numOutputs + plan.numPubInputs + plan.numPrvInputs))
        hi
      dsimp only
      rw [hpref]

/-- **End-to-end soundness of `TopLevelCircuit.toR1CS` at any `OptLevel` (`O0`/`O1`/`O2`).**

Any witness `w` satisfying the compiled R1CS constraints yields a private input `prv`
such that `top.Spec pub prv out` holds on the public signals read directly from `w`,
assuming **only** `top.PublicAssumptions pub` (no private-input assumption):
- `out = readSignals Output w 1` (`.r1cs` signals `1 .. nOutputs`),
- `pub = readSignals PubInput w (1 + size Output)` (`.r1cs` signals
  `1 + nOutputs .. nOutputs + nPubInputs`),
- `cc.fieldPrime = p`, `cc.nOutputs = size Output`, `cc.nPubInputs = size PubInput`,
  and `cc.nPrvInputs = size PrvInput`. -/
theorem TopLevelCircuit.soundness_r1cs_opt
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
    ∃ prv : PrvInput (F p),
      top.Spec (readSignals PubInput w (1 + size Output)) prv (readSignals Output w 1) := by
  unfold TopLevelCircuit.toR1CS at h
  simp only [bind, Except.bind] at h
  cases hplan : top.preparePlan opts with
  | error e => simp [hplan] at h
  | ok plan =>
    simp only [hplan] at h
    obtain ⟨cc0, h0, hfp, hout, hpub, hprv, heq⟩ := compileConstraintsFromPlan_opt_equisat h
    have hcc0 : top.toR1CS { opts with optLevel := .O0 } = .ok cc0 := by
      unfold TopLevelCircuit.toR1CS
      simp only [bind, Except.bind]
      have hplanEq : top.preparePlan { opts with optLevel := .O0 } = .ok plan := hplan
      rw [hplanEq]
      exact h0
    have hspec := TopLevelCircuit.soundness_r1cs_renumberEquisat top hcc0 heq hw hA rfl
    obtain ⟨w0, hagree, hw0⟩ := heq.backward w hw
    have hA0 : top.PublicAssumptions (readSignals PubInput w0 (1 + size Output)) := by
      have hpubEq : readSignals PubInput w0 (1 + size Output) = readSignals PubInput w (1 + size Output) := by
        unfold TopLevelCircuit.preparePlan at hplan; dsimp only at hplan
        obtain ⟨hvalid, _, _, houtVarsEq, _, htail⟩ := prepareCircuitPlanFromFlat_valid hplan
        obtain ⟨_, hPubEq, _⟩ := htail rfl
        have hresLen : (resolveOutputVars
            (Operations.toFlat ((top.main (varFromOffset (ProvablePair PubInput PrvInput) 0)).operations
              (size (ProvablePair PubInput PrvInput))))
            (size (ProvablePair PubInput PrvInput))
            (toElements (M := Output) (top.output (varFromOffset (ProvablePair PubInput PrvInput) 0)
              (size (ProvablePair PubInput PrvInput)))).toList).2.length = size Output := by
          rw [resolveOutputVars_length]; simp
        have hmeta0 : cc0.nOutputs = size Output ∧ cc0.nPubInputs = size PubInput := by
          unfold compileConstraintsFromPlan at h0
          simp only [bind, Except.bind, pure, Except.pure] at h0
          cases hp : processOps plan.vm plan.flatOps
              { nextSignal := 1 + plan.vm.numInputs + plan.witnessCount } with
          | error e => simp [hp] at h0
          | ok r =>
            simp only [hp, Except.ok.injEq] at h0; subst h0
            refine ⟨by rw [hvalid.numOutputs_eq, houtVarsEq, hresLen], ?_⟩
            change plan.numPubInputs = size PubInput
            rw [hPubEq]
            change (size PubInput + size PrvInput) - size PrvInput = size PubInput
            omega
        exact readSignals_congr PubInput fun i hi => hagree (1 + size Output + i) (by omega)
      rw [hpubEq]; exact hA
    obtain ⟨hp0, hout0, hpub0, hprv0, _⟩ :=
      TopLevelCircuit.soundness_r1cs top hcc0 hw0 hA0 rfl
    exact ⟨hfp.trans hp0, hout.trans hout0, hpub.trans hpub0, hprv.trans hprv0, hspec⟩

/-- **End-to-end soundness of `TopLevelCircuit.compile` at any `OptLevel` (`O0`/`O1`/`O2`).** -/
theorem TopLevelCircuit.soundness_compile_opt
    {PubInput PrvInput Output : TypeMap}
    [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]
    (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    {opts : TopLevelOptions}
    {c : CompiledCircuit (F p)}
    (h : top.compile opts = .ok c)
    {w : ℕ → F p} (hw : Sat w c.constraints.constraints)
    (hA : top.PublicAssumptions (readSignals PubInput w (1 + size Output))) :
    c.constraints.fieldPrime = p ∧
    c.constraints.nOutputs = size Output ∧
    c.constraints.nPubInputs = size PubInput ∧
    c.constraints.nPrvInputs = size PrvInput ∧
    ∃ prv : PrvInput (F p),
      top.Spec (readSignals PubInput w (1 + size Output)) prv (readSignals Output w 1) :=
  TopLevelCircuit.soundness_r1cs_opt top (top.toR1CS_of_compile h) hw hA

end TopLevelSoundness

end Backends.Circom
