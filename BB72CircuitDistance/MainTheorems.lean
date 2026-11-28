/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Top-level theorem suite for IBM's pinned `[[72, 12, 6]]` Bivariate Bicycle
(BB72) 6-round noisy syndrome-extraction circuit (`sbravyi/BivariateBicycleCodes@fa77e33`):
  1. Ideal 1-cycle stabilizer-flow theorems for both the standard schedule and
     the valid distance-3 comparison schedule.
  2. Exact circuit distance = 6 in both X-error (Z-basis) and Z-error (X-basis)
     sectors, plus the combined full 15-Pauli CNOT / 3-Pauli idle joint-Pauli
     lower bound and logical-stabilizer conclusion (`InRowSpan`).
  3. Explicit weight-6 physical witnesses in both sectors.
  4. Valid distance-3 comparison schedule counterexample with explicit 3-CNOT
     joint `XX` witness (`physWeight = 3`, silent detectors, nontrivial logical).
  5. Mandatory negative controls (dropped time variant, zero dual separator,
     wrong schedule, dropped readout).
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore
import BB72CircuitDistance.SectorXCert
import BB72CircuitDistance.SectorZCert
import BB72CircuitDistance.StimParser
import BB72CircuitDistance.ScheduleValidity
import BB72CircuitDistance.AllRoundsPersistence
import BB72CircuitDistance.CertR3
import BB72CircuitDistance.CertR12
import BB72CircuitDistance.AltD6Cert
import BB72CircuitDistance.ScheduleSuite

namespace BB72CircuitDistance

/-! ### 1. Ideal 1-Cycle Stabilizer-Flow Theorems (Day 3) -/

/-- Run one noiseless cycle on an arbitrary 72-bit data error `e` (clean ancillas). -/
def runNoiselessCycle (sec : Sector) (sched : Schedule) (e : Nat) : Nat × Nat :=
  execFwd sec (ibmCycle sched 0 false) [] e 0

private theorem runNoiselessCycle_zero (sec : Sector) (sched : Schedule) :
    runNoiselessCycle sec sched 0 = (0, 0) :=
  execFwd_zero sec (ibmCycle sched 0 false)

private theorem runNoiselessCycle_xor (sec : Sector) (sched : Schedule) (e1 e2 : Nat) :
    runNoiselessCycle sec sched (e1 ^^^ e2) =
    ((runNoiselessCycle sec sched e1).1 ^^^ (runNoiselessCycle sec sched e2).1,
     (runNoiselessCycle sec sched e1).2 ^^^ (runNoiselessCycle sec sched e2).2) := by
  simpa [runNoiselessCycle, xorMasks] using
    execFwd_xor sec (ibmCycle sched 0 false) [] [] e1 0 e2 0

private theorem noiseless_cycle_linear (sec : Sector) (sched : Schedule)
    (synFn : Nat → Nat) (hsyn0 : synFn 0 = 0) (hsyn_xor : ∀ a b, synFn (a ^^^ b) = synFn a ^^^ synFn b)
    (hbasis : allRange 72 (fun q =>
      let res := runNoiselessCycle sec sched (1 <<< q)
      ((res.1 &&& ((1 <<< 72) - 1)) == (1 <<< q)) && (res.2 == synFn (1 <<< q))) = true)
    (e : Nat) (he : e < 2 ^ 72) :
    let res := runNoiselessCycle sec sched e
    (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = synFn e := by
  have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdata_xor : ∀ a b,
      ((runNoiselessCycle sec sched (a ^^^ b)).1 &&& ((1 <<< 72) - 1)) =
      ((runNoiselessCycle sec sched a).1 &&& ((1 <<< 72) - 1)) ^^^
      ((runNoiselessCycle sec sched b).1 &&& ((1 <<< 72) - 1)) := by
    intro a b
    rw [runNoiselessCycle_xor]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases ((1 <<< 72) - 1).testBit i <;> simp
  have hfold : ∀ k ≤ 72,
      let x := (List.range k).foldl (fun acc q => if e.testBit q then acc ^^^ (1 <<< q) else acc) 0
      ((runNoiselessCycle sec sched x).1 &&& ((1 <<< 72) - 1)) = x ∧
      (runNoiselessCycle sec sched x).2 = synFn x := by
    intro k hk
    induction k with
    | zero =>
      simp [runNoiselessCycle_zero, hsyn0]
    | succ k ih =>
      have hk72 : k < 72 := hk
      have ih' := ih (Nat.le_of_lt hk72)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      cases e.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [↓reduceIte]
        have hb := allRange_sound 72 _ hbasis k hk72
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        constructor
        · rw [hdata_xor, ih'.1, hb.1]
        · rw [runNoiselessCycle_xor, hsyn_xor, ih'.2, hb.2]
  have hrep := nat_eq_xor_bits 72 e he
  have h72 := hfold 72 (Nat.le_refl 72)
  rw [← hrep] at h72
  exact h72

private theorem hzSyndrome_zero : hzSyndrome 0 = 0 := by decide +kernel
private theorem hxSyndrome_zero : hxSyndrome 0 = 0 := by decide +kernel

private theorem hzSyndrome_xor' (a b : Nat) : hzSyndrome (a ^^^ b) = hzSyndrome a ^^^ hzSyndrome b := by
  have hbit : ∀ x k acc i, (hzSyndrome.go x k acc).testBit i =
      (acc.testBit i || (decide (i < k) && dotGF2 72 (hzRow i) x)) := by
    intro x k
    induction k with
    | zero => intro acc i; simp [hzSyndrome.go]
    | succ k ih =>
      intro acc i
      simp only [hzSyndrome.go]
      rw [ih, Nat.testBit_or]
      by_cases hlt : i < k
      · cases hd : dotGF2 72 (hzRow k) x
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · simp [hlt, Nat.lt_succ_of_lt hlt, Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq
          cases hd : dotGF2 72 (hzRow i) x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ i < k + 1 := by omega
          have hsub : i - k ≠ 0 := by omega
          have htb : (1 : Nat).testBit (i - k) = false := by
            cases hm : i - k with
            | zero => exact absurd hm hsub
            | succ t => simp [Nat.testBit_succ]
          cases hd : dotGF2 72 (hzRow k) x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
  apply Nat.eq_of_testBit_eq; intro i
  unfold hzSyndrome
  rw [Nat.testBit_xor, hbit (a ^^^ b) 36 0 i, hbit a 36 0 i, hbit b 36 0 i, dotGF2_xor_right]
  by_cases hi : i < 36 <;> simp [hi]

private theorem hxSyndrome_xor' (a b : Nat) : hxSyndrome (a ^^^ b) = hxSyndrome a ^^^ hxSyndrome b := by
  have hbit : ∀ x k acc i, (hxSyndrome.go x k acc).testBit i =
      (acc.testBit i || (decide (i < k) && dotGF2 72 (hxRow i) x)) := by
    intro x k
    induction k with
    | zero => intro acc i; simp [hxSyndrome.go]
    | succ k ih =>
      intro acc i
      simp only [hxSyndrome.go]
      rw [ih, Nat.testBit_or]
      by_cases hlt : i < k
      · cases hd : dotGF2 72 (hxRow k) x
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · simp [hlt, Nat.lt_succ_of_lt hlt, Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq
          cases hd : dotGF2 72 (hxRow i) x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ i < k + 1 := by omega
          have hsub : i - k ≠ 0 := by omega
          have htb : (1 : Nat).testBit (i - k) = false := by
            cases hm : i - k with
            | zero => exact absurd hm hsub
            | succ t => simp [Nat.testBit_succ]
          cases hd : dotGF2 72 (hxRow k) x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
  apply Nat.eq_of_testBit_eq; intro i
  unfold hxSyndrome
  rw [Nat.testBit_xor, hbit (a ^^^ b) 36 0 i, hbit a 36 0 i, hbit b 36 0 i, dotGF2_xor_right]
  by_cases hi : i < 36 <;> simp [hi]

/-- **Ideal Stabilizer-Flow Theorem (IBM Standard Schedule, X-errors / Z-checks):**
    One noiseless cycle of IBM's `fa77e33` schedule preserves every 72-bit data X-error `e`
    unchanged and outputs its exact Z-check syndrome `hzSyndrome e`. -/
theorem ibmStandard_noiseless_measures_HZ (e : Nat) (he : e < 2 ^ 72) :
    let res := runNoiselessCycle Sector.X ibmStandardSchedule e
    (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hzSyndrome e :=
  noiseless_cycle_linear Sector.X ibmStandardSchedule hzSyndrome hzSyndrome_zero hzSyndrome_xor'
    (by decide +kernel) e he

/-- **Ideal Stabilizer-Flow Theorem (IBM Standard Schedule, Z-errors / X-checks):**
    One noiseless cycle of IBM's `fa77e33` schedule preserves every 72-bit data Z-error `e`
    unchanged and outputs its exact X-check syndrome `hxSyndrome e`. -/
theorem ibmStandard_noiseless_measures_HX (e : Nat) (he : e < 2 ^ 72) :
    let res := runNoiselessCycle Sector.Z ibmStandardSchedule e
    (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hxSyndrome e :=
  noiseless_cycle_linear Sector.Z ibmStandardSchedule hxSyndrome hxSyndrome_zero hxSyndrome_xor'
    (by decide +kernel) e he

/-- **Ideal Stabilizer-Flow Theorem (Comparison d=3 Schedule, X-errors / Z-checks):**
    Proves that the alternative schedule `comparisonD3Schedule` is a genuinely valid
    BB72 syndrome-extraction schedule measuring the exact same `H_Z` checks! -/
theorem comparisonD3_noiseless_measures_HZ (e : Nat) (he : e < 2 ^ 72) :
    let res := runNoiselessCycle Sector.X comparisonD3Schedule e
    (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hzSyndrome e :=
  noiseless_cycle_linear Sector.X comparisonD3Schedule hzSyndrome hzSyndrome_zero hzSyndrome_xor'
    (by decide +kernel) e he

/-- **Ideal Stabilizer-Flow Theorem (Comparison d=3 Schedule, Z-errors / X-checks):**
    Proves that `comparisonD3Schedule` validly measures `H_X` checks without disturbing data! -/
theorem comparisonD3_noiseless_measures_HX (e : Nat) (he : e < 2 ^ 72) :
    let res := runNoiselessCycle Sector.Z comparisonD3Schedule e
    (res.1 &&& ((1 <<< 72) - 1)) = e ∧ res.2 = hxSyndrome e :=
  noiseless_cycle_linear Sector.Z comparisonD3Schedule hxSyndrome hxSyndrome_zero hxSyndrome_xor'
    (by decide +kernel) e he

/-! ### 2. Full Joint-Pauli Circuit Distance ≥ 6 Theorem (Both Sectors) -/

/-- **Combined Full-Pauli Lower Bound (IBM `fa77e33` BB72 6-Round Circuit):**
    For EVERY physical fault history `hist : List PhysFault` using at most 5 faulty
    physical locations (where each CNOT allows ANY of the 15 two-qubit Paulis at unit
    cost 1, each idle allows ANY of X/Y/Z at unit cost 1, and each prep/meas allows
    a basis flip at unit cost 1):
    - In the Z-basis memory experiment (X-errors): if all 288 sparsified detectors vanish,
      all 12 logical Z observables vanish (`lzLogical = 0`).
    - In the X-basis memory experiment (Z-errors): if all 288 sparsified detectors vanish,
      all 12 logical X observables vanish (`lxLogical = 0`). -/
theorem bb72_full_pauli_distance_ge_6 (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72Circuit ibmStandardSchedule
    let resX := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    let resZ := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    (sparsifyDet resX.2 = 0 → lzLogical resX.1 = 0) ∧
    (sparsifyDet resZ.2 = 0 → lxLogical resZ.1 = 0) :=
  ⟨SectorX.bb72_X_sector_distance_ge_6 hist hw,
   SectorZ.bb72_Z_sector_distance_ge_6 hist hw⟩

/-! ### 3. Explicit Weight-6 Physical Upper Witnesses (Exact Circuit Distance = 6) -/

/-- Tail-recursive sparse fault-history builder (avoids non-tail `List.map` on length 5760). -/
def sparseFaultsAux (entries : List (Nat × PhysFault)) : Nat → List PhysFault → List PhysFault
  | 0, acc => acc
  | n + 1, acc =>
    let f := match entries.find? (fun p => p.1 == n) with
      | some (_, f) => f
      | none => PhysFault.none
    sparseFaultsAux entries n (f :: acc)

def sparseFaults (len : Nat) (entries : List (Nat × PhysFault)) : List PhysFault :=
  sparseFaultsAux entries len []

/-- Strict tail-recursive physical weight counter (avoids non-tail `List.filter` on length 5760). -/
def physWeightTR : List PhysFault → Nat → Nat
  | [], acc => acc
  | f :: fs, acc =>
    if f.isActive then physWeightTR fs (acc + 1) else physWeightTR fs acc

private theorem physWeightTR_eq (hist : List PhysFault) (acc : Nat) :
    physWeightTR hist acc = physWeight hist + acc := by
  induction hist generalizing acc with
  | nil => simp [physWeightTR, physWeight]
  | cons f fs ih =>
    unfold physWeightTR physWeight
    cases hf : f.isActive
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hf]
      exact ih acc
    · simp only [↓reduceIte, List.filter_cons, hf, List.length_cons]
      rw [ih (acc + 1)]
      unfold physWeight
      omega

/-- Strict tail-recursive forward simulator fused with `opFaultMask` (avoids non-tail `List.zipWith`
    and call-by-name WHNF thunk buildup over 5760 operations in Lean's kernel). -/
def execFwdHist (sec : Sector) : List Op → List PhysFault → Nat → Nat → Nat × Nat
  | [], _, st, rec => (st, rec)
  | op :: ops, [], st, rec =>
    match stepOp sec op st rec with
    | (st', rec') =>
      if st' == 0 && rec' == 0 then execFwdHist sec ops [] st' rec'
      else execFwdHist sec ops [] st' rec'
  | op :: ops, f :: fs, st, rec =>
    match stepWithMask sec op (opFaultMask sec op f) st rec with
    | (st', rec') =>
      if st' == 0 && rec' == 0 then execFwdHist sec ops fs st' rec'
      else execFwdHist sec ops fs st' rec'

private theorem execFwdHist_eq (sec : Sector) (ops : List Op) (hist : List PhysFault) (st rec : Nat) :
    execFwdHist sec ops hist st rec =
    execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) st rec := by
  induction ops generalizing hist st rec with
  | nil => rfl
  | cons op ops ih =>
    cases hist with
    | nil =>
      simp only [List.zipWith, execFwd, execFwdHist, ite_self]
      simpa [List.zipWith_nil_right] using ih [] (stepOp sec op st rec).1 (stepOp sec op st rec).2
    | cons f fs =>
      simp only [List.zipWith, execFwd, execFwdHist, ite_self]
      exact ih fs _ _

/-- X-error sector weight-6 witness on IBM `fa77e33`: cycle 5, slot 7 `IDLE` on
    data qubits `[0, 3, 6, 12, 27, 30]` (op indices `[4176, 4179, 4182, 4188, 4203, 4206]`). -/
def witnessX6 : List PhysFault :=
  sparseFaults 4207 [
    (4176, PhysFault.single Pauli.X),
    (4179, PhysFault.single Pauli.X),
    (4182, PhysFault.single Pauli.X),
    (4188, PhysFault.single Pauli.X),
    (4203, PhysFault.single Pauli.X),
    (4206, PhysFault.single Pauli.X)
  ]

/-- Z-error sector weight-6 witness on IBM `fa77e33`: cycle 5, slot 7 `IDLE` on
    data qubits `[0, 1, 2, 3, 20, 22]` (op indices `[4176, 4177, 4178, 4179, 4196, 4198]`). -/
def witnessZ6 : List PhysFault :=
  sparseFaults 4199 [
    (4176, PhysFault.single Pauli.Z),
    (4177, PhysFault.single Pauli.Z),
    (4178, PhysFault.single Pauli.Z),
    (4179, PhysFault.single Pauli.Z),
    (4196, PhysFault.single Pauli.Z),
    (4198, PhysFault.single Pauli.Z)
  ]

theorem bb72_X_sector_witness_weight_6 :
    let ops := ibmBB72Circuit ibmStandardSchedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops witnessX6) 0 0
    physWeight witnessX6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := by
  have h1 : physWeightTR witnessX6 0 = 6 := by decide +kernel
  have h2 : let res := execFwdHist Sector.X (ibmBB72Circuit ibmStandardSchedule) witnessX6 0 0
      sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

theorem bb72_Z_sector_witness_weight_6 :
    let ops := ibmBB72Circuit ibmStandardSchedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops witnessZ6) 0 0
    physWeight witnessZ6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 := by
  have h1 : physWeightTR witnessZ6 0 = 6 := by decide +kernel
  have h2 : let res := execFwdHist Sector.Z (ibmBB72Circuit ibmStandardSchedule) witnessZ6 0 0
      sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

/-! ### 4. Valid Distance-3 Comparison Schedule Counterexample (Day 6) -/

/-- Valid comparison schedule weight-3 witness: cycle 0, slot 5 `CNOT_X` joint `XX` faults
    on `(Xcheck:0, data:2)`, `(Xcheck:14, data:16)`, `(Xcheck:28, data:24)`
    (op indices `[396, 410, 424]`). -/
def witnessComparisonD3 : List PhysFault :=
  sparseFaults 425 [
    (396, PhysFault.pair Pauli.X Pauli.X),
    (410, PhysFault.pair Pauli.X Pauli.X),
    (424, PhysFault.pair Pauli.X Pauli.X)
  ]

theorem comparison_schedule_witness_weight_3 :
    let ops := ibmBB72Circuit comparisonD3Schedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops witnessComparisonD3) 0 0
    physWeight witnessComparisonD3 = 3 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := by
  have h1 : physWeightTR witnessComparisonD3 0 = 3 := by decide +kernel
  have h2 : let res := execFwdHist Sector.X (ibmBB72Circuit comparisonD3Schedule) witnessComparisonD3 0 0
      sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

/-! ### 5. Mandatory Negative Controls (Days 4 & 6) -/

/-- Negative control 1 (Day 4): Dropping a valid time variant from bucket 0 invalidates
    the backward catalogue coverage check (`bwdCheckCatalogue` returns `false`). -/
theorem neg_control_dropped_time_variant :
    let badBuckets : Vec180 (List Nat) :=
      { SectorX.buckets with b0 := { SectorX.buckets.b0 with v0 := SectorX.buckets.b0.v0.tail } }
    bwdCheckCatalogue Sector.X (ibmBB72Circuit ibmStandardSchedule)
      SectorX.keys badBuckets SectorX.keyTrie = false := by
  decide +kernel

/-- Negative control 2 (Day 4): Replacing a dual-parity separator with `0` is rejected by `guards256`. -/
theorem neg_control_zero_separator :
    guards256 0 [SectorX.buckets.get 0, SectorX.buckets.get 1, SectorX.buckets.get 2,
                 SectorX.buckets.get 3, SectorX.buckets.get 4] = false := by
  decide +kernel

/-- Negative control 3 (Day 6): Evaluating the standard-schedule certificate against the
    valid distance-3 comparison schedule is rejected by `bwdCheckCatalogue`. -/
theorem neg_control_wrong_schedule :
    bwdCheckCatalogue Sector.X (ibmBB72Circuit comparisonD3Schedule)
      SectorX.keys SectorX.buckets SectorX.keyTrie = false := by
  decide +kernel

/-- Tail-recursive helper to drop all ops matching a predicate `p`. -/
private def dropOpsTR (p : Op → Bool) : List Op → List Op → List Op
  | [], acc => acc.reverse
  | op :: ops, acc =>
    if p op then dropOpsTR p ops acc else dropOpsTR p ops (op :: acc)

/-- Negative control 4 (Day 6): Dropping one Z-check readout operation (`measZ 0 180 true`
    in cycle 5) from the circuit invalidates the standard-schedule catalogue coverage check. -/
theorem neg_control_dropped_readout :
    let dropped := dropOpsTR (fun op =>
      match op with | .measZ 0 180 true => true | _ => false) (ibmBB72Circuit ibmStandardSchedule) []
    bwdCheckCatalogue Sector.X dropped
      SectorX.keys SectorX.buckets SectorX.keyTrie = false := by
  decide +kernel

/-- Negative control 5 (Astra Audit Fix #4): Corrupting the ACTUAL X-sector dual separator
    for the hitting 5-tuple `(0, 67, 87, 96, 107)` inside `SectorX.sepTrie` (`v7.v6.v1`)
    causes `checkOrbitRep ... 0` to FAIL (`false`). -/
theorem neg_control_corrupted_real_separator_X :
    let badLeaf := { SectorX.sepTrie.v7.v6 with v1 := [((0, 67, 87, 96, 107), 0)] }
    let badMid := { SectorX.sepTrie.v7 with v6 := badLeaf }
    let badSepTrie : SepTrie := { SectorX.sepTrie with v7 := badMid }
    checkOrbitRep SectorX.keys SectorX.buckets SectorX.pairTrie badSepTrie 0 = false := by
  decide +kernel

/-! ### 6. Phase 2 Headline Theorems: Verified `.stim` Bridge & Stabilizer Membership -/

/-- **Full-Pauli Stabilizer-Membership Theorem (IBM `fa77e33` BB72 6-Round Circuit):**
    Strengthens `bb72_full_pauli_distance_ge_6` by composing the terminal clean-cycle
    zero-syndrome theorem (`tail_cycle_silent_zero_syndrome`) with our GF(2) basis-reconstruction
    theorems (`ker_hz_ker_lz_in_hxRowSpan` / `ker_hx_ker_lx_in_hzRowSpan`), explicitly concluding
    that every silent `≤ 5`-fault final data error lies strictly in the stabilizer group (`InRowSpan`). -/
theorem bb72_full_pauli_silent_is_stabilizer (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72Circuit ibmStandardSchedule
    let resX := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    let resZ := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    (sparsifyDet resX.2 = 0 → lzLogical resX.1 = 0 ∧ InRowSpan hxIndepRows (resX.1 &&& ((1 <<< 72) - 1))) ∧
    (sparsifyDet resZ.2 = 0 → lxLogical resZ.1 = 0 ∧ InRowSpan hzIndepRows (resZ.1 &&& ((1 <<< 72) - 1))) := by
  have hall := bb72_all_rounds_silent_is_stabilizer 6 hist hw
  have hdist := bb72_full_pauli_distance_ge_6 hist hw
  exact ⟨fun h => ⟨hdist.1 h, hall.1 h⟩, fun h => ⟨hdist.2 h, hall.2 h⟩⟩

/-- **End-to-End Verified `.stim` Bridge Theorem (Z-Memory / X-Error Sector):**
    Directly from the verbatim pinned `.stim` circuit text `pinnedStimR6ZLines`
    (`manifests/bb72_fa77e33_r6_z.stim`), parsed and validated purely inside Lean 4's kernel:
    for EVERY physical fault history `hist` of weight `≤ 5` on the compiled `.stim` op stream `ops`,
    if all 288 sparsified detectors vanish, then all 12 logical Z observables vanish AND the
    final 72-bit data X-error is strictly an X-stabilizer (`InRowSpan hxIndepRows`)! -/
theorem bb72_stim_Z_memory_silent_is_stabilizer :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.X 6 pinnedStimR6ZLines = some ops ∧
      ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
        let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
        sparsifyDet res.2 = 0 →
        lzLogical res.1 = 0 ∧ InRowSpan hxIndepRows (res.1 &&& ((1 <<< 72) - 1)) := by
  refine ⟨stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule), pinnedStimR6Z_compiles, ?_⟩
  intro hist hw res hdet
  obtain ⟨hist', hw', hex⟩ := liftHistFromStripped Sector.X (ibmBB72Circuit ibmStandardSchedule) hist
  have hw5 : physWeight hist' ≤ 5 := hw' ▸ hw
  have hmain := (bb72_full_pauli_silent_is_stabilizer hist' hw5).1
  dsimp only [res] at hdet ⊢
  rw [← hex] at hdet ⊢
  exact hmain hdet

/-- **End-to-End Verified `.stim` Bridge Theorem (X-Memory / Z-Error Sector):**
    Directly from the verbatim pinned `.stim` circuit text `pinnedStimR6XLines`
    (`manifests/bb72_fa77e33_r6_x.stim`), parsed and validated purely inside Lean 4's kernel:
    for EVERY physical fault history `hist` of weight `≤ 5` on the compiled `.stim` op stream `ops`,
    if all 288 sparsified detectors vanish, then all 12 logical X observables vanish AND the
    final 72-bit data Z-error is strictly a Z-stabilizer (`InRowSpan hzIndepRows`)! -/
theorem bb72_stim_X_memory_silent_is_stabilizer :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.Z 6 pinnedStimR6XLines = some ops ∧
      ∀ (hist : List PhysFault), physWeight hist ≤ 5 →
        let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
        sparsifyDet res.2 = 0 →
        lxLogical res.1 = 0 ∧ InRowSpan hzIndepRows (res.1 &&& ((1 <<< 72) - 1)) := by
  refine ⟨stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule), pinnedStimR6X_compiles, ?_⟩
  intro hist hw res hdet
  obtain ⟨hist', hw', hex⟩ := liftHistFromStripped Sector.Z (ibmBB72Circuit ibmStandardSchedule) hist
  have hw5 : physWeight hist' ≤ 5 := hw' ▸ hw
  have hmain := (bb72_full_pauli_silent_is_stabilizer hist' hw5).2
  dsimp only [res] at hdet ⊢
  rw [← hex] at hdet ⊢
  exact hmain hdet

/-- **Parsed `.stim` Weight-6 Upper Witness (Z-Memory / X-Error Sector):**
    Directly on the kernel-compiled op stream of `pinnedStimR6ZLines`, `witnessX6` has
    `physWeight = 6`, vanishes on all 288 detectors, and flips a logical Z observable. -/
theorem bb72_stim_Z_memory_witness_weight_6 :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.X 6 pinnedStimR6ZLines = some ops ∧
      let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops witnessX6) 0 0
      physWeight witnessX6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := by
  refine ⟨stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule), pinnedStimR6Z_compiles, ?_⟩
  have h1 : physWeightTR witnessX6 0 = 6 := by decide +kernel
  have h2 : let res := execFwdHist Sector.X (stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule)) witnessX6 0 0
      sparsifyDet res.2 = 0 ∧ lzLogical res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

/-- **Parsed `.stim` Weight-6 Upper Witness (X-Memory / Z-Error Sector):**
    Directly on the kernel-compiled op stream of `pinnedStimR6XLines`, `witnessZ6` has
    `physWeight = 6`, vanishes on all 288 detectors, and flips a logical X observable. -/
theorem bb72_stim_X_memory_witness_weight_6 :
    ∃ ops : List Op,
      parseAndCompileStimLines Sector.Z 6 pinnedStimR6XLines = some ops ∧
      let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops witnessZ6) 0 0
      physWeight witnessZ6 = 6 ∧ sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 := by
  refine ⟨stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule), pinnedStimR6X_compiles, ?_⟩
  have h1 : physWeightTR witnessZ6 0 = 6 := by decide +kernel
  have h2 : let res := execFwdHist Sector.Z (stripNoiselessIdle (ibmBB72Circuit ibmStandardSchedule)) witnessZ6 0 0
      sparsifyDet res.2 = 0 ∧ lxLogical res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

/-- **IBM Basis-Specific Reset Equivalence Corollary (`∀ R : Nat`, Both Sectors):**
    Under IBM `decoder_setup.py`'s exact basis-specific reset semantics (`execFwdIBM`),
    every silent weight `≤ 5` fault history on `ibmBB72CircuitR R ibmStandardSchedule`
    vanishes on all 12 logical observables AND leaves a pure stabilizer error (`InRowSpan`)! -/
theorem bb72_all_rounds_ibm_reset_silent_is_stabilizer (R : Nat) (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72CircuitR R ibmStandardSchedule
    let resX := execFwdIBM Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    let resZ := execFwdIBM Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    (sparsifyDetR (36 * (R + 2)) resX.2 = 0 → lzLogical resX.1 = 0 ∧ InRowSpan hxIndepRows (resX.1 &&& ((1 <<< 72) - 1))) ∧
    (sparsifyDetR (36 * (R + 2)) resZ.2 = 0 → lxLogical resZ.1 = 0 ∧ InRowSpan hzIndepRows (resZ.1 &&& ((1 <<< 72) - 1))) := by
  have hlt72 : ∀ x : Nat, (x &&& ((1 <<< 72) - 1)) < 2 ^ 72 := fun x => by
    have h1shl : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [h1shl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt x (Nat.pow_pos (by omega))
  have hInSpan_xor : ∀ (rows : List Nat) (a b : Nat), InRowSpan rows a → InRowSpan rows b → InRowSpan rows (a ^^^ b) := by
    intro rows a b ⟨ca, hla, ha⟩ ⟨cb, hlb, hb⟩
    refine ⟨List.zipWith Bool.xor ca cb, by rw [List.length_zipWith, hla, hlb, Nat.min_self], ?_⟩
    have hgo : ∀ (rs : List Nat) (xa xb : List Bool) (acc1 acc2 : Nat),
        xa.length = rs.length → xb.length = rs.length →
        (List.zipWith (fun b r => if b then r else 0) (List.zipWith Bool.xor xa xb) rs).foldl (· ^^^ ·) (acc1 ^^^ acc2) =
        (List.zipWith (fun b r => if b then r else 0) xa rs).foldl (· ^^^ ·) acc1 ^^^
        (List.zipWith (fun b r => if b then r else 0) xb rs).foldl (· ^^^ ·) acc2 := by
      intro rs; induction rs with
      | nil => intro xa xb _ _ ha' hb'; cases xa <;> cases xb <;> simp at ha' hb' ⊢
      | cons r rs ih =>
        intro xa xb acc1 acc2 ha' hb'
        cases xa with | nil => simp at ha' | cons x1 xs1 =>
        cases xb with | nil => simp at hb' | cons x2 xs2 =>
          simp only [List.length_cons, Nat.succ.injEq] at ha' hb'
          simp only [List.zipWith_cons_cons, List.foldl_cons]
          have hstep : (acc1 ^^^ acc2) ^^^ (if (x1 ^^ x2) = true then r else 0) =
              (acc1 ^^^ if x1 = true then r else 0) ^^^ (acc2 ^^^ if x2 = true then r else 0) := by
            cases x1 <;> cases x2 <;> simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]
          rw [hstep]; exact ih xs1 xs2 _ _ ha' hb'
    rw [ha, hb]; simpa using (hgo rows ca cb 0 0 hla hlb).symm
  have hEqX := ibm_reset_equiv_mod_stabilizers R Sector.X ibmStandardSchedule ibmStandardSchedule_valid_cnot_flow hist
  have hEqZ := ibm_reset_equiv_mod_stabilizers R Sector.Z ibmStandardSchedule ibmStandardSchedule_valid_cnot_flow hist
  have hLean := bb72_all_rounds_silent_is_stabilizer R hist hw
  constructor
  · intro hdet
    dsimp only at hEqX hLean hdet ⊢
    rw [hEqX.1] at hdet
    have hlz_lean := bb72_X_sector_all_rounds_distance_ge_6 R hist hw hdet
    have hlz_ibm : lzLogical (execFwdIBM Sector.X (ibmBB72CircuitR R ibmStandardSchedule)
        (List.zipWith (opFaultMask Sector.X) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 = 0 := by
      rw [lzLogical_mask72, hEqX.2.1, ← lzLogical_mask72]; exact hlz_lean
    refine ⟨hlz_ibm, ?_⟩
    have hsp := hInSpan_xor hxIndepRows _ _ hEqX.2.2 (hLean.1 hdet)
    have hsimp : (((execFwdIBM Sector.X (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.X) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) ^^^
                  ((execFwd Sector.X (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.X) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1))) ^^^
                  ((execFwd Sector.X (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.X) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) =
                 ((execFwdIBM Sector.X (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.X) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hsimp] at hsp; exact hsp
  · intro hdet
    dsimp only at hEqZ hLean hdet ⊢
    rw [hEqZ.1] at hdet
    have hlx_lean := bb72_Z_sector_all_rounds_distance_ge_6 R hist hw hdet
    have hlx_ibm : lxLogical (execFwdIBM Sector.Z (ibmBB72CircuitR R ibmStandardSchedule)
        (List.zipWith (opFaultMask Sector.Z) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 = 0 := by
      rw [lxLogical_mask72, hEqZ.2.1, ← lxLogical_mask72]; exact hlx_lean
    refine ⟨hlx_ibm, ?_⟩
    have hsp := hInSpan_xor hzIndepRows _ _ hEqZ.2.2 (hLean.2 hdet)
    have hsimp : (((execFwdIBM Sector.Z (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.Z) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) ^^^
                  ((execFwd Sector.Z (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.Z) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1))) ^^^
                  ((execFwd Sector.Z (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.Z) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) =
                 ((execFwdIBM Sector.Z (ibmBB72CircuitR R ibmStandardSchedule) (List.zipWith (opFaultMask Sector.Z) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hsimp] at hsp; exact hsp

end BB72CircuitDistance
