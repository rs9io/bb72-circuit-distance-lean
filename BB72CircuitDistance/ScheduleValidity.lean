/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Full ancilla-flow schedule validity, swapped-slot negative control, and formal
reset-convention equivalence modulo stabilizers (IBM `decoder_setup.py` basis-specific
reset vs. Lean's two-sector reset clearing).
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore

namespace BB72CircuitDistance

/-! ### 1. Full Ancilla-Flow Schedule Validity Criterion (IBM CNOT-Map Equivalence) -/

/-- Pure noiseless CNOT layers of one depth-7 BB72 syndrome-extraction cycle. -/
def ibmCycleCnots (sched : Schedule) : List Op :=
  let s0_cnotZ := match sched.sZ 0 with
    | none => []
    | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false)
  let s15 := ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).flatMap fun t =>
    let cx := match sched.sX t with
      | none => []
      | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)
    let cz := match sched.sZ t with
      | none => []
      | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false)
    cx ++ cz
  let s6_cnotX := match sched.sX 6 with
    | none => []
    | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)
  s0_cnotZ ++ s15 ++ s6_cnotX

/-- Check that a schedule's 7 slots satisfy IBM's full CNOT-map & ancilla-flow criterion:
    1. `sX 0 = none` and `sZ 6 = none`; `sX` visits directions `0..5` bijectively on slots `1..6`,
       and `sZ` visits directions `0..5` bijectively on slots `0..5`.
    2. No slot `t ∈ 1..5` couples X-checks and Z-checks to the same data block (`L: 0..2` vs `R: 3..5`).
    3. **Full X-ancilla stabilizer flow:** every `X_{xAnc j}` propagates through `ibmCycleCnots` to
       `X_{hxRow j} ⊗ X_{xAnc j}` with ZERO leakage onto any Z-ancilla!
    4. **Full Z-ancilla stabilizer flow:** every `Z_{zAnc i}` propagates through `ibmCycleCnots` to
       `Z_{hzRow i} ⊗ Z_{zAnc i}` with ZERO leakage onto any X-ancilla!
    5. **Data preservation & syndrome extraction:** every single-qubit data X-error `q < 72` maps to
       `(1 <<< q) ^^^ (hzSyndrome (1 <<< q) <<< 72)` (zero X-ancilla leakage), and every data Z-error
       maps to `(1 <<< q) ^^^ (hxSyndrome (1 <<< q) <<< 108)` (zero Z-ancilla leakage)! -/
def Schedule.isValidCnotFlow (sched : Schedule) : Bool :=
  let slotsOk :=
    (sched.sX 0 == none) && (sched.sZ 6 == none) &&
    (allRange 6 fun d => ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : List (Fin 7)).any (fun t => sched.sX t == some d)) &&
    (allRange 6 fun d => ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).any (fun t => sched.sZ t == some d)) &&
    ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).all (fun t =>
      match sched.sX t, sched.sZ t with
      | some dx, some dz => (dx < 3) != (dz < 3)
      | _, _ => true)
  let cnots := ibmCycleCnots sched
  let xAncFlow := allRange 36 fun j =>
    (execFwd Sector.X cnots [] (1 <<< xAncWire j) 0).1 == (hxRow j ^^^ (1 <<< xAncWire j))
  let zAncFlow := allRange 36 fun i =>
    (execFwd Sector.Z cnots [] (1 <<< zAncWire i) 0).1 == (hzRow i ^^^ (1 <<< zAncWire i))
  let dataFlowX := allRange 72 fun q =>
    (execFwd Sector.X cnots [] (1 <<< q) 0).1 == ((1 <<< q) ^^^ (hzSyndrome (1 <<< q) <<< 72))
  let dataFlowZ := allRange 72 fun q =>
    (execFwd Sector.Z cnots [] (1 <<< q) 0).1 == ((1 <<< q) ^^^ (hxSyndrome (1 <<< q) <<< 108))
  slotsOk && xAncFlow && zAncFlow && dataFlowX && dataFlowZ

/-- Astra referee regression schedule: swaps X-check slots 1 and 5 of `ibmStandardSchedule`
    (`sX = [none, 0, 4, 3, 5, 1, 2]`, `sZ = [3, 5, 0, 1, 2, 4, none]`).
    This schedule STILL passes naive data-only noiseless readout tests, yet breaks
    X/Z crossing order and leaks X-ancilla errors onto Z-ancillas! -/
def astraSwappedSlotSchedule : Schedule where
  sX | 0 => none | 1 => some 0 | 2 => some 4 | 3 => some 3
     | 4 => some 5 | 5 => some 1 | 6 => some 2
  sZ | 0 => some 3 | 1 => some 5 | 2 => some 0 | 3 => some 1
     | 4 => some 2 | 5 => some 4 | 6 => none

theorem ibmStandardSchedule_valid_cnot_flow : ibmStandardSchedule.isValidCnotFlow = true := by
  decide +kernel

theorem altGoodD6Schedule_valid_cnot_flow : altGoodD6Schedule.isValidCnotFlow = true := by
  decide +kernel

theorem hookD5Schedule_valid_cnot_flow : hookD5Schedule.isValidCnotFlow = true := by
  decide +kernel

theorem hookD4Schedule_valid_cnot_flow : hookD4Schedule.isValidCnotFlow = true := by
  decide +kernel

theorem comparisonD3Schedule_valid_cnot_flow : comparisonD3Schedule.isValidCnotFlow = true := by
  decide +kernel

/-- **Permanent Negative-Control Regression Test (Astra Audit Fix #2):**
    Swapping X-check slots 1 and 5 of IBM's standard schedule is REJECTED by `isValidCnotFlow`! -/
theorem neg_control_astra_swapped_slot_rejected :
    astraSwappedSlotSchedule.isValidCnotFlow = false := by
  decide +kernel

/-! ### 2. IBM Basis-Specific Reset Convention vs. Two-Sector Reset Clearing -/

/-- IBM `decoder_setup.py` forward single-op semantics: identical to `stepOp` except
    `prepX` does NOT clear `xAnc` in `Sector.X` (`simulate_circuitX`) and
    `prepZ` does NOT clear `zAnc` in `Sector.Z` (`simulate_circuitZ`). -/
def stepOpIBM (sec : Sector) (op : Op) (st rec : Nat) : Nat × Nat :=
  match op with
  | .prepX j _ =>
    match sec with
    | .X => (st, rec)
    | .Z =>
      let q := xAncWire j
      (if st.testBit q then st ^^^ (1 <<< q) else st, rec)
  | .prepZ j _ =>
    match sec with
    | .X =>
      let q := zAncWire j
      (if st.testBit q then st ^^^ (1 <<< q) else st, rec)
    | .Z => (st, rec)
  | _ => stepOp sec op st rec

def stepWithMaskIBM (sec : Sector) (op : Op) (m : Nat) (st rec : Nat) : Nat × Nat :=
  if opFaultBefore op then
    stepOpIBM sec op (st ^^^ m) rec
  else
    let (st', rec') := stepOpIBM sec op st rec
    (st' ^^^ m, rec')

/-- IBM `decoder_setup.py` forward circuit execution. -/
def execFwdIBM (sec : Sector) : List Op → List Nat → Nat → Nat → Nat × Nat
  | [], _, st, rec => (st, rec)
  | op :: ops, [], st, rec =>
    let (st', rec') := stepOpIBM sec op st rec
    execFwdIBM sec ops [] st' rec'
  | op :: ops, m :: ms, st, rec =>
    let (st', rec') := stepWithMaskIBM sec op m st rec
    execFwdIBM sec ops ms st' rec'

/-- Residual frame difference invariant between IBM's basis-specific reset and Lean's
    two-sector reset clearing. -/
def ResetDiffInv (sec : Sector) (d : Nat) : Prop :=
  d < 2 ^ 144 ∧
  match sec with
  | .X =>
    (∀ j < 36, d.testBit (zAncWire j) = false) ∧
    hzSyndrome (d &&& ((1 <<< 72) - 1)) = 0 ∧
    lzLogical (d &&& ((1 <<< 72) - 1)) = 0
  | .Z =>
    (∀ j < 36, d.testBit (xAncWire j) = false) ∧
    hxSyndrome (d &&& ((1 <<< 72) - 1)) = 0 ∧
    lxLogical (d &&& ((1 <<< 72) - 1)) = 0

private theorem hzSyndrome_zero' : hzSyndrome 0 = 0 := by decide +kernel
private theorem hxSyndrome_zero' : hxSyndrome 0 = 0 := by decide +kernel
private theorem lzLogical_zero' : lzLogical 0 = 0 := by decide +kernel
private theorem lxLogical_zero' : lxLogical 0 = 0 := by decide +kernel

theorem hzSyndrome_testBit (x i : Nat) :
    (hzSyndrome x).testBit i = (decide (i < 36) && dotGF2 72 (hzRow i) x) := by
  have hbit : ∀ k acc, (hzSyndrome.go x k acc).testBit i =
      (acc.testBit i || (decide (i < k) && dotGF2 72 (hzRow i) x)) := by
    intro k; induction k with
    | zero => intro acc; simp [hzSyndrome.go]
    | succ k ih =>
      intro acc; simp only [hzSyndrome.go]; rw [ih, Nat.testBit_or]
      by_cases hlt : i < k
      · cases dotGF2 72 (hzRow k) x <;>
          simp [hlt, Nat.lt_succ_of_lt hlt, Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq; cases dotGF2 72 (hzRow i) x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ i < k + 1 := by omega
          have htb : (1 : Nat).testBit (i - k) = false := by
            cases hm : i - k with | zero => omega | succ t => simp [Nat.testBit_succ]
          cases dotGF2 72 (hzRow k) x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
  unfold hzSyndrome; simpa using hbit 36 0

theorem hxSyndrome_testBit (x i : Nat) :
    (hxSyndrome x).testBit i = (decide (i < 36) && dotGF2 72 (hxRow i) x) := by
  have hbit : ∀ k acc, (hxSyndrome.go x k acc).testBit i =
      (acc.testBit i || (decide (i < k) && dotGF2 72 (hxRow i) x)) := by
    intro k; induction k with
    | zero => intro acc; simp [hxSyndrome.go]
    | succ k ih =>
      intro acc; simp only [hxSyndrome.go]; rw [ih, Nat.testBit_or]
      by_cases hlt : i < k
      · cases dotGF2 72 (hxRow k) x <;>
          simp [hlt, Nat.lt_succ_of_lt hlt, Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq; cases dotGF2 72 (hxRow i) x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ i < k + 1 := by omega
          have htb : (1 : Nat).testBit (i - k) = false := by
            cases hm : i - k with | zero => omega | succ t => simp [Nat.testBit_succ]
          cases dotGF2 72 (hxRow k) x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
  unfold hxSyndrome; simpa using hbit 36 0

theorem lzLogical_testBit (x i : Nat) :
    (lzLogical x).testBit i = (decide (i < 12) && dotGF2 72 (lzRow i) x) := by
  have hbit : ∀ k acc, (lzLogical.go x k acc).testBit i =
      (acc.testBit i || (decide (i < k) && dotGF2 72 (lzRow i) x)) := by
    intro k; induction k with
    | zero => intro acc; simp [lzLogical.go]
    | succ k ih =>
      intro acc; simp only [lzLogical.go]; rw [ih, Nat.testBit_or]
      by_cases hlt : i < k
      · cases dotGF2 72 (lzRow k) x <;>
          simp [hlt, Nat.lt_succ_of_lt hlt, Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq; cases dotGF2 72 (lzRow i) x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ i < k + 1 := by omega
          have htb : (1 : Nat).testBit (i - k) = false := by
            cases hm : i - k with | zero => omega | succ t => simp [Nat.testBit_succ]
          cases dotGF2 72 (lzRow k) x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
  unfold lzLogical; simpa using hbit 12 0

theorem lxLogical_testBit (x i : Nat) :
    (lxLogical x).testBit i = (decide (i < 12) && dotGF2 72 (lxRow i) x) := by
  have hbit : ∀ k acc, (lxLogical.go x k acc).testBit i =
      (acc.testBit i || (decide (i < k) && dotGF2 72 (lxRow i) x)) := by
    intro k; induction k with
    | zero => intro acc; simp [lxLogical.go]
    | succ k ih =>
      intro acc; simp only [lxLogical.go]; rw [ih, Nat.testBit_or]
      by_cases hlt : i < k
      · cases dotGF2 72 (lxRow k) x <;>
          simp [hlt, Nat.lt_succ_of_lt hlt, Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq; cases dotGF2 72 (lxRow i) x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ i < k + 1 := by omega
          have htb : (1 : Nat).testBit (i - k) = false := by
            cases hm : i - k with | zero => omega | succ t => simp [Nat.testBit_succ]
          cases dotGF2 72 (lxRow k) x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
  unfold lxLogical; simpa using hbit 12 0

theorem hzSyndrome_zero_lzLogical_zero_in_hxRowSpan (e : Nat) (he : e < 2 ^ 72)
    (hhz : hzSyndrome e = 0) (hlz : lzLogical e = 0) : InRowSpan hxIndepRows e := by
  apply ker_hz_ker_lz_in_hxRowSpan e he
  · intro c hc
    have h := congrArg (fun n => n.testBit c) hhz
    rw [hzSyndrome_testBit, Nat.zero_testBit, decide_eq_true hc, Bool.true_and] at h
    exact h
  · intro a ha
    have h := congrArg (fun n => n.testBit a) hlz
    rw [lzLogical_testBit, Nat.zero_testBit, decide_eq_true ha, Bool.true_and] at h
    exact h

theorem hxSyndrome_zero_lxLogical_zero_in_hzRowSpan (e : Nat) (he : e < 2 ^ 72)
    (hhx : hxSyndrome e = 0) (hlx : lxLogical e = 0) : InRowSpan hzIndepRows e := by
  apply ker_hx_ker_lx_in_hzRowSpan e he
  · intro c hc
    have h := congrArg (fun n => n.testBit c) hhx
    rw [hxSyndrome_testBit, Nat.zero_testBit, decide_eq_true hc, Bool.true_and] at h
    exact h
  · intro a ha
    have h := congrArg (fun n => n.testBit a) hlx
    rw [lxLogical_testBit, Nat.zero_testBit, decide_eq_true ha, Bool.true_and] at h
    exact h

private theorem hzSyndrome_xor_sv (a b : Nat) : hzSyndrome (a ^^^ b) = hzSyndrome a ^^^ hzSyndrome b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, hzSyndrome_testBit, hzSyndrome_testBit, hzSyndrome_testBit, dotGF2_xor_right]
  by_cases hi : i < 36 <;> simp [hi]

private theorem hxSyndrome_xor_sv (a b : Nat) : hxSyndrome (a ^^^ b) = hxSyndrome a ^^^ hxSyndrome b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, hxSyndrome_testBit, hxSyndrome_testBit, hxSyndrome_testBit, dotGF2_xor_right]
  by_cases hi : i < 36 <;> simp [hi]

private theorem hxRow_hz_lz_zero :
    allRange 36 (fun j => (hzSyndrome (hxRow j) == 0) && (lzLogical (hxRow j) == 0) && decide (hxRow j < 2 ^ 72)) = true := by
  decide +kernel

private theorem hzRow_hx_lx_zero :
    allRange 36 (fun i => (hxSyndrome (hzRow i) == 0) && (lxLogical (hzRow i) == 0) && decide (hzRow i < 2 ^ 72)) = true := by
  decide +kernel

private theorem execFwd_append_sv (sec : Sector) (xs ys : List Op) (ms : List Nat) (st rec : Nat) :
    execFwd sec (xs ++ ys) ms st rec =
    let mid := execFwd sec xs (ms.take xs.length) st rec
    execFwd sec ys (ms.drop xs.length) mid.1 mid.2 := by
  induction xs generalizing ms st rec with
  | nil => simp [execFwd]
  | cons x xs ih =>
    cases ms with
    | nil =>
      simp only [List.cons_append, execFwd, List.take_nil, List.drop_nil]
      simpa only [List.take_nil, List.drop_nil] using ih [] _ _
    | cons m ms =>
      simp only [List.cons_append, execFwd, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      exact ih ms _ _

private theorem execFwdIBM_append_sv (sec : Sector) (xs ys : List Op) (ms : List Nat) (st rec : Nat) :
    execFwdIBM sec (xs ++ ys) ms st rec =
    let mid := execFwdIBM sec xs (ms.take xs.length) st rec
    execFwdIBM sec ys (ms.drop xs.length) mid.1 mid.2 := by
  induction xs generalizing ms st rec with
  | nil => simp [execFwdIBM]
  | cons x xs ih =>
    cases ms with
    | nil =>
      simp only [List.cons_append, execFwdIBM, List.take_nil, List.drop_nil]
      simpa only [List.take_nil, List.drop_nil] using ih [] _ _
    | cons m ms =>
      simp only [List.cons_append, execFwdIBM, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      exact ih ms _ _

private theorem execFwdIBM_eq_execFwd_of_no_same_prep (sec : Sector) (ops : List Op)
    (hno : ∀ op ∈ ops, match sec, op with | .X, .prepX _ _ => False | .Z, .prepZ _ _ => False | _, _ => True)
    (ms : List Nat) (st rec : Nat) :
    execFwdIBM sec ops ms st rec = execFwd sec ops ms st rec := by
  induction ops generalizing ms st rec with
  | nil => rfl
  | cons op ops ih =>
    have hop := hno op (List.mem_cons_self ..)
    have hops := fun o ho => hno o (List.mem_cons_of_mem op ho)
    have hstep : ∀ s r, stepOpIBM sec op s r = stepOp sec op s r := by
      intro s r; cases sec <;> cases op <;> simp_all [stepOpIBM, stepOp]
    cases ms with
    | nil => simp only [execFwdIBM, execFwd, hstep]; exact ih hops [] _ _
    | cons m ms =>
      simp only [execFwdIBM, execFwd, stepWithMaskIBM, stepWithMask, hstep]
      exact ih hops ms _ _

private theorem execFwd_no_meas_rec0 (sec : Sector) (ops : List Op) (s : Nat)
    (hno : ∀ op ∈ ops, match op with | .measX _ _ _ | .measZ _ _ _ => False | _ => True) :
    (execFwd sec ops [] s 0).2 = 0 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have hop := hno op (List.mem_cons_self ..)
    have hops := fun o ho => hno o (List.mem_cons_of_mem op ho)
    cases op with
    | cnot c t n =>
      simp only [execFwd]
      have hr : (stepOp sec (Op.cnot c t n) s 0).2 = 0 := by cases sec <;> rfl
      rw [hr]; exact ih _ hops
    | prepX j n =>
      simp only [execFwd]
      have hr : (stepOp sec (Op.prepX j n) s 0).2 = 0 := by rfl
      rw [hr]; exact ih _ hops
    | prepZ j n =>
      simp only [execFwd]
      have hr : (stepOp sec (Op.prepZ j n) s 0).2 = 0 := by rfl
      rw [hr]; exact ih _ hops
    | idle q n =>
      simp only [execFwd, stepOp]; exact ih s hops
    | measX _ _ _ | measZ _ _ _ => exact absurd hop id

private theorem cnots_preserve_ResetDiffInv (sec : Sector) (sched : Schedule)
    (hval : sched.isValidCnotFlow = true) (d : Nat) (hd : ResetDiffInv sec d) :
    ResetDiffInv sec (execFwd sec (ibmCycleCnots sched) [] d 0).1 ∧
    (execFwd sec (ibmCycleCnots sched) [] d 0).2 = 0 := by
  have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hcnots_no_meas : ∀ op ∈ ibmCycleCnots sched,
      match op with | .measX _ _ _ | .measZ _ _ _ => False | _ => True := by
    intro op hop
    unfold ibmCycleCnots at hop
    simp only [List.mem_append, List.mem_flatMap] at hop
    rcases hop with (h0 | h15) | h6
    · cases hsz : sched.sZ 0 with
      | none => rw [hsz] at h0; simp at h0
      | some _ => rw [hsz] at h0; simp only [List.mem_map] at h0; rcases h0 with ⟨_, _, rfl⟩; trivial
    · rcases h15 with ⟨t, _, ht⟩
      rcases ht with hx | hz
      · cases hsx : sched.sX t with
        | none => rw [hsx] at hx; simp at hx
        | some _ => rw [hsx] at hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; trivial
      · cases hsz : sched.sZ t with
        | none => rw [hsz] at hz; simp at hz
        | some _ => rw [hsz] at hz; simp only [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; trivial
    · cases hsx : sched.sX 6 with
      | none => rw [hsx] at h6; simp at h6
      | some _ => rw [hsx] at h6; simp only [List.mem_map] at h6; rcases h6 with ⟨_, _, rfl⟩; trivial
  refine ⟨?_, execFwd_no_meas_rec0 sec (ibmCycleCnots sched) d hcnots_no_meas⟩
  unfold Schedule.isValidCnotFlow at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨_, hxAnc⟩, hzAnc⟩, hdataX⟩, hdataZ⟩
  have hbit_lt144 : ∀ q, q < 144 → (1 : Nat) <<< q < 2 ^ 144 := fun q hq => by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
  have hlt36_shl : ∀ v s, v < 2 ^ 36 → s ≤ 108 → (v <<< s) < 2 ^ 144 := fun v s hv hs => by
    rw [Nat.shiftLeft_eq]
    calc v * 2 ^ s < 2 ^ 36 * 2 ^ s := Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos (by omega))
      _ = 2 ^ (36 + s) := (Nat.pow_add 2 36 s).symm
      _ ≤ 2 ^ 144 := Nat.pow_le_pow_right (by omega) (by omega)
  have hhz_lt36 : ∀ x, hzSyndrome x < 2 ^ 36 := by
    intro x
    have hgo : ∀ k ≤ 36, ∀ acc < 2 ^ 36, hzSyndrome.go x k acc < 2 ^ 36 := by
      intro k hk; induction k with
      | zero => intro acc h; exact h
      | succ k ih =>
        intro acc hacc; simp only [hzSyndrome.go]
        apply ih (Nat.le_of_lt hk)
        cases dotGF2 72 (hzRow k) x
        · simp [hacc]
        · simp only [↓reduceIte]
          apply Nat.or_lt_two_pow hacc
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hk
    exact hgo 36 (Nat.le_refl 36) 0 (Nat.pow_pos (by omega))
  have hhx_lt36 : ∀ x, hxSyndrome x < 2 ^ 36 := by
    intro x
    have hgo : ∀ k ≤ 36, ∀ acc < 2 ^ 36, hxSyndrome.go x k acc < 2 ^ 36 := by
      intro k hk; induction k with
      | zero => intro acc h; exact h
      | succ k ih =>
        intro acc hacc; simp only [hxSyndrome.go]
        apply ih (Nat.le_of_lt hk)
        cases dotGF2 72 (hxRow k) x
        · simp [hacc]
        · simp only [↓reduceIte]
          apply Nat.or_lt_two_pow hacc
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hk
    exact hgo 36 (Nat.le_refl 36) 0 (Nat.pow_pos (by omega))
  have hand_xor : ∀ a b, ((a ^^^ b) &&& ((1 <<< 72) - 1)) = (a &&& ((1 <<< 72) - 1)) ^^^ (b &&& ((1 <<< 72) - 1)) := by
    intro a b; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases ((1 <<< 72) - 1).testBit i <;> simp
  have hfold_row_xor : ∀ (rowFn : Nat → Nat) (wireFn : Nat → Nat) (a b : Nat),
      (List.range 36).foldl (fun acc j => if (a ^^^ b).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 =
      (List.range 36).foldl (fun acc j => if a.testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 ^^^
      (List.range 36).foldl (fun acc j => if b.testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 := by
    intro rowFn wireFn a b
    have hgo : ∀ n x1 x2,
        (List.range n).foldl (fun acc j => if (a ^^^ b).testBit (wireFn j) then acc ^^^ rowFn j else acc) (x1 ^^^ x2) =
        (List.range n).foldl (fun acc j => if a.testBit (wireFn j) then acc ^^^ rowFn j else acc) x1 ^^^
        (List.range n).foldl (fun acc j => if b.testBit (wireFn j) then acc ^^^ rowFn j else acc) x2 := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro x1 x2
        rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [ih x1 x2, Nat.testBit_xor]
        cases a.testBit (wireFn n) <;> cases b.testBit (wireFn n)
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
        · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.xor_assoc]
        · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.xor_assoc, Nat.xor_comm _ (rowFn n), ← Nat.xor_assoc]
        · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
          symm
          rw [Nat.xor_assoc, ← Nat.xor_assoc (rowFn n), Nat.xor_comm (rowFn n) _,
              Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simpa using hgo 36 0 0
  have hfold_row_zero : ∀ (rowFn : Nat → Nat) (wireFn : Nat → Nat),
      (List.range 36).foldl (fun acc j => if (0 : Nat).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 = 0 := by
    intro rowFn wireFn
    have : ∀ n, (List.range n).foldl (fun acc j => if (0 : Nat).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, ih]
        simp [Nat.zero_testBit]
    exact this 36
  have hfold_row_none : ∀ (rowFn : Nat → Nat) (wireFn : Nat → Nat) (q : Nat),
      (∀ j < 36, wireFn j ≠ q) →
      (List.range 36).foldl (fun acc j => if (1 <<< q).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 = 0 := by
    intro rowFn wireFn q hne
    have hgo : ∀ n ≤ 36,
        (List.range n).foldl (fun acc j => if (1 <<< q).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 = 0 := by
      intro n hn; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hn)]
        have htb : (1 <<< q).testBit (wireFn n) = false := by
          rw [Nat.testBit_shiftLeft]
          by_cases hle : q ≤ wireFn n
          · have hsub : wireFn n - q ≠ 0 := by have := hne n hn; omega
            cases hm : wireFn n - q with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
          · simp [hle]
        simp [htb]
    exact hgo 36 (Nat.le_refl 36)
  have hfold_row_hit : ∀ (rowFn : Nat → Nat) (wireFn : Nat → Nat)
      (hinj : ∀ j1 j2, wireFn j1 = wireFn j2 → j1 = j2) (j0 : Nat) (hj0 : j0 < 36),
      (List.range 36).foldl (fun acc j => if (1 <<< wireFn j0).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 =
      rowFn j0 := by
    intro rowFn wireFn hinj j0 hj0
    have hgo : ∀ n ≤ 36,
        (List.range n).foldl (fun acc j => if (1 <<< wireFn j0).testBit (wireFn j) then acc ^^^ rowFn j else acc) 0 =
        if j0 < n then rowFn j0 else 0 := by
      intro n hn; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hn)]
        by_cases heq : j0 = n
        · subst heq
          have htb : (1 <<< wireFn j0).testBit (wireFn j0) = true := by simp [Nat.testBit_shiftLeft]
          simp [htb, Nat.lt_irrefl]
        · have hne : wireFn n ≠ wireFn j0 := fun h => heq (hinj n j0 h).symm
          have htb : (1 <<< wireFn j0).testBit (wireFn n) = false := by
            rw [Nat.testBit_shiftLeft]
            by_cases hle : wireFn j0 ≤ wireFn n
            · have hsub : wireFn n - wireFn j0 ≠ 0 := by omega
              cases hm : wireFn n - wireFn j0 with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
            · simp [hle]
          have hlt_iff : (j0 < n + 1) ↔ (j0 < n) := by omega
          simp [htb, hlt_iff]
    simpa [hj0] using hgo 36 (Nat.le_refl 36)
  have hmask72_lt : ∀ q < 72, (1 <<< q) &&& ((1 <<< 72) - 1) = 1 <<< q := fun q hq => by
    rw [h1shl72, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
  have hmask72_ge : ∀ q, 72 ≤ q → (1 <<< q) &&& ((1 <<< 72) - 1) = 0 := fun q hq => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, h1shl72, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hi : i < 72
    · have hlt : ¬ q ≤ i := by omega
      simp [hi, hlt]
    · simp [hi]
  have hmask72_id : ∀ v, v < 2 ^ 72 → v &&& ((1 <<< 72) - 1) = v := fun v hv => by
    rw [h1shl72, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
  have hrep := nat_eq_xor_bits 144 d hd.1
  cases sec with
  | X =>
    have hfoldX : ∀ k ≤ 144,
        let x := (List.range k).foldl (fun acc q => if d.testBit q then acc ^^^ (1 <<< q) else acc) 0
        (execFwd Sector.X (ibmCycleCnots sched) [] x 0).1 < 2 ^ 144 ∧
        ((execFwd Sector.X (ibmCycleCnots sched) [] x 0).1 &&& ((1 <<< 72) - 1)) =
          (x &&& ((1 <<< 72) - 1)) ^^^
          (List.range 36).foldl (fun acc j => if x.testBit (xAncWire j) then acc ^^^ hxRow j else acc) 0 ∧
        (∀ j < 36, (execFwd Sector.X (ibmCycleCnots sched) [] x 0).1.testBit (zAncWire j) =
          (hzSyndrome (x &&& ((1 <<< 72) - 1))).testBit j) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, execFwd_zero, Prod.fst, Nat.zero_and, hzSyndrome_zero',
          Nat.zero_testBit, hfold_row_zero, Nat.xor_zero]
        exact ⟨Nat.pow_pos (by omega), rfl, fun _ _ => trivial⟩
      | succ k ih =>
        have ih' := ih (Nat.le_of_lt hk)
        clear ih
        dsimp only
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        by_cases htb : d.testBit k = true
        · simp only [htb, ↓reduceIte]
          let x := (List.range k).foldl (fun acc q => if d.testBit q then acc ^^^ (1 <<< q) else acc) 0
          change (execFwd Sector.X (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1 < 2 ^ 144 ∧
            ((execFwd Sector.X (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1 &&& ((1 <<< 72) - 1)) =
              ((x ^^^ (1 <<< k)) &&& ((1 <<< 72) - 1)) ^^^
              (List.range 36).foldl (fun acc j => if (x ^^^ (1 <<< k)).testBit (xAncWire j) then acc ^^^ hxRow j else acc) 0 ∧
            (∀ j < 36, (execFwd Sector.X (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1.testBit (zAncWire j) =
              (hzSyndrome ((x ^^^ (1 <<< k)) &&& ((1 <<< 72) - 1))).testBit j)
          have hex_xor : (execFwd Sector.X (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1 =
              (execFwd Sector.X (ibmCycleCnots sched) [] x 0).1 ^^^ (execFwd Sector.X (ibmCycleCnots sched) [] (1 <<< k) 0).1 := by
            have h := execFwd_xor Sector.X (ibmCycleCnots sched) [] [] x 0 (1 <<< k) 0
            simp only [xorMasks, Nat.xor_zero] at h
            exact congrArg Prod.fst h
          by_cases hk72 : k < 72
          · have hb := allRange_sound 72 _ hdataX k hk72
            simp only [beq_iff_eq] at hb
            have hlt_k : (execFwd Sector.X (ibmCycleCnots sched) [] (1 <<< k) 0).1 < 2 ^ 144 := by
              rw [hb]; exact Nat.xor_lt_two_pow (hbit_lt144 k (by omega)) (hlt36_shl _ 72 (hhz_lt36 _) (by omega))
            have hshl72_and : ((hzSyndrome (1 <<< k) <<< 72) &&& ((1 <<< 72) - 1)) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and, h1shl72, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.zero_testBit]
              by_cases hi : i < 72
              · have hlt : ¬ 72 ≤ i := by omega
                simp [hi, hlt]
              · simp [hi]
            refine ⟨?_, ?_, ?_⟩
            · rw [hex_xor]; exact Nat.xor_lt_two_pow ih'.1 hlt_k
            · rw [hex_xor, hand_xor, hb, hand_xor, hmask72_lt k hk72, hshl72_and, Nat.xor_zero,
                  ih'.2.1, hand_xor, hmask72_lt k hk72, hfold_row_xor]
              have hx0 := hfold_row_none hxRow xAncWire k (fun j _ => by unfold xAncWire; omega)
              rw [hx0, Nat.xor_zero, Nat.xor_assoc, Nat.xor_comm _ (1 <<< k), ← Nat.xor_assoc]
            · intro j hj
              rw [hex_xor, Nat.testBit_xor, ih'.2.2 j hj, hb, Nat.testBit_xor, hand_xor, hmask72_lt k hk72,
                  hzSyndrome_xor_sv, Nat.testBit_xor]
              have hq0 : (1 <<< k).testBit (zAncWire j) = false := by
                rw [Nat.testBit_shiftLeft]
                have hle : k ≤ zAncWire j := by simp [zAncWire]; omega
                have hsub : zAncWire j - k ≠ 0 := by simp [zAncWire]; omega
                cases hm : zAncWire j - k with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
              have hsz : (hzSyndrome (1 <<< k) <<< 72).testBit (zAncWire j) = (hzSyndrome (1 <<< k)).testBit j := by
                rw [Nat.testBit_shiftLeft]; simp [zAncWire]
              rw [hq0, Bool.false_xor, hsz]
          · by_cases hk108 : k < 108
            · exfalso
              have hz := hd.2.1 (k - 72) (by omega)
              have heq : zAncWire (k - 72) = k := by simp [zAncWire]; omega
              rw [heq, htb] at hz; cases hz
            · have hj : k - 108 < 36 := by omega
              have hkeq : xAncWire (k - 108) = k := by simp [xAncWire]; omega
              have hb := allRange_sound 36 _ hxAnc (k - 108) hj
              simp only [beq_iff_eq, hkeq] at hb
              have hrow_props := allRange_sound 36 _ hxRow_hz_lz_zero (k - 108) hj
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow_props
              have hrow_lt72 : hxRow (k - 108) < 2 ^ 72 := hrow_props.2
              have hlt_k : (execFwd Sector.X (ibmCycleCnots sched) [] (1 <<< k) 0).1 < 2 ^ 144 := by
                rw [hb]
                exact Nat.xor_lt_two_pow (Nat.lt_trans hrow_lt72 (Nat.pow_lt_pow_right (by omega) (by omega))) (hbit_lt144 k (by omega))
              refine ⟨?_, ?_, ?_⟩
              · rw [hex_xor]; exact Nat.xor_lt_two_pow ih'.1 hlt_k
              · rw [hex_xor, hand_xor, hb, hand_xor, hmask72_id _ hrow_lt72, hmask72_ge k (by omega), Nat.xor_zero,
                    ih'.2.1, hand_xor, hmask72_ge k (by omega), Nat.xor_zero, hfold_row_xor]
                have hhit := hfold_row_hit hxRow xAncWire (fun a b h => by unfold xAncWire at h; omega) (k - 108) hj
                rw [hkeq] at hhit
                rw [hhit, Nat.xor_assoc]
              · intro j hj'
                rw [hex_xor, Nat.testBit_xor, ih'.2.2 j hj', hb, Nat.testBit_xor, hand_xor, hmask72_ge k (by omega), Nat.xor_zero]
                have hr0 : (hxRow (k - 108)).testBit (zAncWire j) = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow_lt72 (Nat.pow_le_pow_right (by omega) (by simp [zAncWire])))
                have hk0 : (1 <<< k).testBit (zAncWire j) = false := by
                  rw [Nat.testBit_shiftLeft]; have : ¬ k ≤ zAncWire j := by simp [zAncWire]; omega
                  simp [this]
                rw [hr0, hk0, Bool.false_xor, Bool.xor_false]
        · simp only [htb, ↓reduceIte]; exact ih'
    have h144 := hfoldX 144 (Nat.le_refl 144)
    rw [← hrep] at h144
    have hsum_zero :
        let s := (List.range 36).foldl (fun acc j => if d.testBit (xAncWire j) then acc ^^^ hxRow j else acc) 0
        hzSyndrome s = 0 ∧ lzLogical s = 0 := by
      have hgo : ∀ n ≤ 36,
          let s := (List.range n).foldl (fun acc j => if d.testBit (xAncWire j) then acc ^^^ hxRow j else acc) 0
          hzSyndrome s = 0 ∧ lzLogical s = 0 := by
        intro n hn; induction n with
        | zero => exact ⟨hzSyndrome_zero', lzLogical_zero'⟩
        | succ n ih =>
          have ih' := ih (Nat.le_of_lt hn)
          rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          cases d.testBit (xAncWire n)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
          · simp only [↓reduceIte]
            have hr := allRange_sound 36 _ hxRow_hz_lz_zero n hn
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
            exact ⟨by rw [hzSyndrome_xor_sv, ih'.1, hr.1.1]; rfl,
                   by rw [lzLogical_xor, ih'.2, hr.1.2]; rfl⟩
      exact hgo 36 (Nat.le_refl 36)
    refine ⟨h144.1, ?_, ?_, ?_⟩
    · intro j hj; rw [h144.2.2 j hj, hd.2.2.1]; exact Nat.zero_testBit j
    · rw [h144.2.1, hzSyndrome_xor_sv, hd.2.2.1, hsum_zero.1]; rfl
    · rw [h144.2.1, lzLogical_xor, hd.2.2.2, hsum_zero.2]; rfl
  | Z =>
    have hfoldZ : ∀ k ≤ 144,
        let x := (List.range k).foldl (fun acc q => if d.testBit q then acc ^^^ (1 <<< q) else acc) 0
        (execFwd Sector.Z (ibmCycleCnots sched) [] x 0).1 < 2 ^ 144 ∧
        ((execFwd Sector.Z (ibmCycleCnots sched) [] x 0).1 &&& ((1 <<< 72) - 1)) =
          (x &&& ((1 <<< 72) - 1)) ^^^
          (List.range 36).foldl (fun acc i => if x.testBit (zAncWire i) then acc ^^^ hzRow i else acc) 0 ∧
        (∀ j < 36, (execFwd Sector.Z (ibmCycleCnots sched) [] x 0).1.testBit (xAncWire j) =
          (hxSyndrome (x &&& ((1 <<< 72) - 1))).testBit j) := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, execFwd_zero, Prod.fst, Nat.zero_and, hxSyndrome_zero',
          Nat.zero_testBit, hfold_row_zero, Nat.xor_zero]
        exact ⟨Nat.pow_pos (by omega), rfl, fun _ _ => trivial⟩
      | succ k ih =>
        have ih' := ih (Nat.le_of_lt hk)
        clear ih
        dsimp only
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        by_cases htb : d.testBit k = true
        · simp only [htb, ↓reduceIte]
          let x := (List.range k).foldl (fun acc q => if d.testBit q then acc ^^^ (1 <<< q) else acc) 0
          change (execFwd Sector.Z (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1 < 2 ^ 144 ∧
            ((execFwd Sector.Z (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1 &&& ((1 <<< 72) - 1)) =
              ((x ^^^ (1 <<< k)) &&& ((1 <<< 72) - 1)) ^^^
              (List.range 36).foldl (fun acc i => if (x ^^^ (1 <<< k)).testBit (zAncWire i) then acc ^^^ hzRow i else acc) 0 ∧
            (∀ j < 36, (execFwd Sector.Z (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1.testBit (xAncWire j) =
              (hxSyndrome ((x ^^^ (1 <<< k)) &&& ((1 <<< 72) - 1))).testBit j)
          have hex_xor : (execFwd Sector.Z (ibmCycleCnots sched) [] (x ^^^ (1 <<< k)) 0).1 =
              (execFwd Sector.Z (ibmCycleCnots sched) [] x 0).1 ^^^ (execFwd Sector.Z (ibmCycleCnots sched) [] (1 <<< k) 0).1 := by
            have h := execFwd_xor Sector.Z (ibmCycleCnots sched) [] [] x 0 (1 <<< k) 0
            simp only [xorMasks, Nat.xor_zero] at h
            exact congrArg Prod.fst h
          by_cases hk72 : k < 72
          · have hb := allRange_sound 72 _ hdataZ k hk72
            simp only [beq_iff_eq] at hb
            have hlt_k : (execFwd Sector.Z (ibmCycleCnots sched) [] (1 <<< k) 0).1 < 2 ^ 144 := by
              rw [hb]; exact Nat.xor_lt_two_pow (hbit_lt144 k (by omega)) (hlt36_shl _ 108 (hhx_lt36 _) (by omega))
            have hshl108_and : ((hxSyndrome (1 <<< k) <<< 108) &&& ((1 <<< 72) - 1)) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i
              rw [Nat.testBit_and, h1shl72, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.zero_testBit]
              by_cases hi : i < 72
              · have hlt : ¬ 108 ≤ i := by omega
                simp [hi, hlt]
              · simp [hi]
            refine ⟨?_, ?_, ?_⟩
            · rw [hex_xor]; exact Nat.xor_lt_two_pow ih'.1 hlt_k
            · rw [hex_xor, hand_xor, hb, hand_xor, hmask72_lt k hk72, hshl108_and, Nat.xor_zero,
                  ih'.2.1, hand_xor, hmask72_lt k hk72, hfold_row_xor]
              have hz0 := hfold_row_none hzRow zAncWire k (fun i _ => by unfold zAncWire; omega)
              rw [hz0, Nat.xor_zero, Nat.xor_assoc, Nat.xor_comm _ (1 <<< k), ← Nat.xor_assoc]
            · intro j hj
              rw [hex_xor, Nat.testBit_xor, ih'.2.2 j hj, hb, Nat.testBit_xor, hand_xor, hmask72_lt k hk72,
                  hxSyndrome_xor_sv, Nat.testBit_xor]
              have hq0 : (1 <<< k).testBit (xAncWire j) = false := by
                rw [Nat.testBit_shiftLeft]
                have hle : k ≤ xAncWire j := by simp [xAncWire]; omega
                have hsub : xAncWire j - k ≠ 0 := by simp [xAncWire]; omega
                cases hm : xAncWire j - k with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
              have hsx : (hxSyndrome (1 <<< k) <<< 108).testBit (xAncWire j) = (hxSyndrome (1 <<< k)).testBit j := by
                rw [Nat.testBit_shiftLeft]; simp [xAncWire]
              rw [hq0, Bool.false_xor, hsx]
          · by_cases hk108 : k < 108
            · have hi : k - 72 < 36 := by omega
              have hkeq : zAncWire (k - 72) = k := by simp [zAncWire]; omega
              have hb := allRange_sound 36 _ hzAnc (k - 72) hi
              simp only [beq_iff_eq, hkeq] at hb
              have hrow_props := allRange_sound 36 _ hzRow_hx_lx_zero (k - 72) hi
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow_props
              have hrow_lt72 : hzRow (k - 72) < 2 ^ 72 := hrow_props.2
              have hlt_k : (execFwd Sector.Z (ibmCycleCnots sched) [] (1 <<< k) 0).1 < 2 ^ 144 := by
                rw [hb]
                exact Nat.xor_lt_two_pow (Nat.lt_trans hrow_lt72 (Nat.pow_lt_pow_right (by omega) (by omega))) (hbit_lt144 k (by omega))
              refine ⟨?_, ?_, ?_⟩
              · rw [hex_xor]; exact Nat.xor_lt_two_pow ih'.1 hlt_k
              · rw [hex_xor, hand_xor, hb, hand_xor, hmask72_id _ hrow_lt72, hmask72_ge k (by omega), Nat.xor_zero,
                    ih'.2.1, hand_xor, hmask72_ge k (by omega), Nat.xor_zero, hfold_row_xor]
                have hhit := hfold_row_hit hzRow zAncWire (fun a b h => by unfold zAncWire at h; omega) (k - 72) hi
                rw [hkeq] at hhit
                rw [hhit, Nat.xor_assoc]
              · intro j hj'
                rw [hex_xor, Nat.testBit_xor, ih'.2.2 j hj', hb, Nat.testBit_xor, hand_xor, hmask72_ge k (by omega), Nat.xor_zero]
                have hr0 : (hzRow (k - 72)).testBit (xAncWire j) = false :=
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow_lt72 (Nat.pow_le_pow_right (by omega) (by unfold xAncWire; omega)))
                have hk0 : (1 <<< k).testBit (xAncWire j) = false := by
                  rw [Nat.testBit_shiftLeft]
                  have hle : k ≤ xAncWire j := by simp [xAncWire]; omega
                  have hsub : xAncWire j - k ≠ 0 := by simp [xAncWire]; omega
                  cases hm : xAncWire j - k with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
                rw [hr0, hk0, Bool.false_xor, Bool.xor_false]
            · exfalso
              have hx := hd.2.1 (k - 108) (by omega)
              have heq : xAncWire (k - 108) = k := by simp [xAncWire]; omega
              rw [heq, htb] at hx; cases hx
        · simp only [htb, ↓reduceIte]; exact ih'
    have h144 := hfoldZ 144 (Nat.le_refl 144)
    rw [← hrep] at h144
    have hsum_zero :
        let s := (List.range 36).foldl (fun acc i => if d.testBit (zAncWire i) then acc ^^^ hzRow i else acc) 0
        hxSyndrome s = 0 ∧ lxLogical s = 0 := by
      have hgo : ∀ n ≤ 36,
          let s := (List.range n).foldl (fun acc i => if d.testBit (zAncWire i) then acc ^^^ hzRow i else acc) 0
          hxSyndrome s = 0 ∧ lxLogical s = 0 := by
        intro n hn; induction n with
        | zero => exact ⟨hxSyndrome_zero', lxLogical_zero'⟩
        | succ n ih =>
          have ih' := ih (Nat.le_of_lt hn)
          rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          cases d.testBit (zAncWire n)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
          · simp only [↓reduceIte]
            have hr := allRange_sound 36 _ hzRow_hx_lx_zero n hn
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
            exact ⟨by rw [hxSyndrome_xor_sv, ih'.1, hr.1.1]; rfl,
                   by rw [lxLogical_xor, ih'.2, hr.1.2]; rfl⟩
      exact hgo 36 (Nat.le_refl 36)
    refine ⟨h144.1, ?_, ?_, ?_⟩
    · intro j hj; rw [h144.2.2 j hj, hd.2.2.1]; exact Nat.zero_testBit j
    · rw [h144.2.1, hxSyndrome_xor_sv, hd.2.2.1, hsum_zero.1]; rfl
    · rw [h144.2.1, lxLogical_xor, hd.2.2.2, hsum_zero.2]; rfl

private theorem ResetDiffInv_zero (sec : Sector) : ResetDiffInv sec 0 := by
  cases sec <;> refine ⟨Nat.pow_pos (by omega), fun _ _ => Nat.zero_testBit _, ?_, ?_⟩
  · exact hzSyndrome_zero'
  · exact lzLogical_zero'
  · exact hxSyndrome_zero'
  · exact lxLogical_zero'

private theorem clearBit_xor_self (s1 s2 q : Nat) :
    (if s1.testBit q then s1 ^^^ (1 <<< q) else s1) ^^^
    (if s2.testBit q then s2 ^^^ (1 <<< q) else s2) =
    if (s1 ^^^ s2).testBit q then (s1 ^^^ s2) ^^^ (1 <<< q) else (s1 ^^^ s2) := by
  rw [Nat.testBit_xor]
  cases s1.testBit q <;> cases s2.testBit q <;>
    simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]

private theorem xor_mask72_unchanged_of_ge72 (d q : Nat) (hq : 72 ≤ q) :
    ((d ^^^ (1 <<< q)) &&& ((1 <<< 72) - 1)) = (d &&& ((1 <<< 72) - 1)) := by
  have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, h1shl72, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 72
  · have hq0 : (1 <<< q).testBit i = false := by
      rw [Nat.testBit_shiftLeft]; have : ¬ q ≤ i := by omega
      simp [this]
    simp [hi, hq0]
  · simp [hi]

private theorem flipBit_unconstrained_preserves_ResetDiffInv (sec : Sector) (q : Nat)
    (hq_data : 72 ≤ q) (hq144 : q < 144)
    (hq_free : match sec with | .X => ∀ j < 36, q ≠ zAncWire j | .Z => ∀ j < 36, q ≠ xAncWire j)
    (d : Nat) (hd : ResetDiffInv sec d) :
    ResetDiffInv sec (d ^^^ (1 <<< q)) := by
  have h1shl : (1 : Nat) <<< q < 2 ^ 144 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq144
  have hand_same := xor_mask72_unchanged_of_ge72 d q hq_data
  cases sec with
  | X =>
    refine ⟨Nat.xor_lt_two_pow hd.1 h1shl, ?_, ?_, ?_⟩
    · intro j hj
      have hne := hq_free j hj
      rw [Nat.testBit_xor, hd.2.1 j hj, Nat.testBit_shiftLeft]
      by_cases hle : q ≤ zAncWire j
      · have hsub : zAncWire j - q ≠ 0 := by omega
        cases hm : zAncWire j - q with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
      · simp [hle]
    · rw [hand_same]; exact hd.2.2.1
    · rw [hand_same]; exact hd.2.2.2
  | Z =>
    refine ⟨Nat.xor_lt_two_pow hd.1 h1shl, ?_, ?_, ?_⟩
    · intro j hj
      have hne := hq_free j hj
      rw [Nat.testBit_xor, hd.2.1 j hj, Nat.testBit_shiftLeft]
      by_cases hle : q ≤ xAncWire j
      · have hsub : xAncWire j - q ≠ 0 := by omega
        cases hm : xAncWire j - q with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
      · simp [hle]
    · rw [hand_same]; exact hd.2.2.1
    · rw [hand_same]; exact hd.2.2.2

private theorem clearBit_preserves_ResetDiffInv_other (sec : Sector) (q : Nat)
    (hq_data : 72 ≤ q) (hq144 : q < 144) (d : Nat) (hd : ResetDiffInv sec d) :
    ResetDiffInv sec (if d.testBit q then d ^^^ (1 <<< q) else d) := by
  have h1shl : (1 : Nat) <<< q < 2 ^ 144 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq144
  have hand_same := xor_mask72_unchanged_of_ge72 d q hq_data
  cases htb : d.testBit q
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hd
  · simp only [↓reduceIte]
    cases sec with
    | X =>
      refine ⟨Nat.xor_lt_two_pow hd.1 h1shl, ?_, ?_, ?_⟩
      · intro j hj
        by_cases heq : q = zAncWire j
        · subst heq; rw [hd.2.1 j hj] at htb; cases htb
        · rw [Nat.testBit_xor, hd.2.1 j hj, Nat.testBit_shiftLeft]
          by_cases hle : q ≤ zAncWire j
          · have hsub : zAncWire j - q ≠ 0 := by omega
            cases hm : zAncWire j - q with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
          · simp [hle]
      · rw [hand_same]; exact hd.2.2.1
      · rw [hand_same]; exact hd.2.2.2
    | Z =>
      refine ⟨Nat.xor_lt_two_pow hd.1 h1shl, ?_, ?_, ?_⟩
      · intro j hj
        by_cases heq : q = xAncWire j
        · subst heq; rw [hd.2.1 j hj] at htb; cases htb
        · rw [Nat.testBit_xor, hd.2.1 j hj, Nat.testBit_shiftLeft]
          by_cases hle : q ≤ xAncWire j
          · have hsub : xAncWire j - q ≠ 0 := by omega
            cases hm : xAncWire j - q with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
          · simp [hle]
      · rw [hand_same]; exact hd.2.2.1
      · rw [hand_same]; exact hd.2.2.2

private theorem prepList_preserves_ResetDiffInv (sec : Sector) (ops : List Op)
    (hpreps : ∀ op ∈ ops, (∃ j n, j < 36 ∧ op = Op.prepX j n) ∨ (∃ j n, j < 36 ∧ op = Op.prepZ j n))
    (ms : List Nat) (st1 st2 rec : Nat) (hd : ResetDiffInv sec (st1 ^^^ st2)) :
    ResetDiffInv sec ((execFwdIBM sec ops ms st1 rec).1 ^^^ (execFwd sec ops ms st2 rec).1) ∧
    (execFwdIBM sec ops ms st1 rec).2 = (execFwd sec ops ms st2 rec).2 := by
  have hstep1 : ∀ (op : Op) (m s1 s2 r : Nat),
      ((∃ j n, j < 36 ∧ op = Op.prepX j n) ∨ (∃ j n, j < 36 ∧ op = Op.prepZ j n)) →
      ResetDiffInv sec (s1 ^^^ s2) →
      ResetDiffInv sec ((stepWithMaskIBM sec op m s1 r).1 ^^^ (stepWithMask sec op m s2 r).1) ∧
      (stepWithMaskIBM sec op m s1 r).2 = (stepWithMask sec op m s2 r).2 := by
    intro op m s1 s2 r hop hinv
    have hmx : ∀ a b, (a ^^^ m) ^^^ (b ^^^ m) = a ^^^ b := fun a b => by
      simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]
    rcases hop with ⟨j, n, hj, rfl⟩ | ⟨j, n, hj, rfl⟩
    · simp only [stepWithMaskIBM, stepWithMask, opFaultBefore, Bool.false_eq_true, ↓reduceIte,
        stepOpIBM, stepOp]
      cases sec with
      | X =>
        refine ⟨?_, rfl⟩
        rw [hmx]
        cases s2.testBit (xAncWire j)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv
        · simp only [↓reduceIte]; rw [← Nat.xor_assoc]
          exact flipBit_unconstrained_preserves_ResetDiffInv Sector.X (xAncWire j)
            (by unfold xAncWire; omega) (by unfold xAncWire; omega)
            (fun i _ => by unfold xAncWire zAncWire; omega) _ hinv
      | Z =>
        refine ⟨?_, rfl⟩
        rw [hmx, clearBit_xor_self]
        exact clearBit_preserves_ResetDiffInv_other Sector.Z (xAncWire j)
          (by unfold xAncWire; omega) (by unfold xAncWire; omega) _ hinv
    · simp only [stepWithMaskIBM, stepWithMask, opFaultBefore, Bool.false_eq_true, ↓reduceIte,
        stepOpIBM, stepOp]
      cases sec with
      | X =>
        refine ⟨?_, rfl⟩
        rw [hmx, clearBit_xor_self]
        exact clearBit_preserves_ResetDiffInv_other Sector.X (zAncWire j)
          (by unfold zAncWire; omega) (by unfold zAncWire; omega) _ hinv
      | Z =>
        refine ⟨?_, rfl⟩
        rw [hmx]
        cases s2.testBit (zAncWire j)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv
        · simp only [↓reduceIte]; rw [← Nat.xor_assoc]
          exact flipBit_unconstrained_preserves_ResetDiffInv Sector.Z (zAncWire j)
            (by unfold zAncWire; omega) (by unfold zAncWire; omega)
            (fun i _ => by unfold xAncWire zAncWire; omega) _ hinv
  induction ops generalizing ms st1 st2 rec with
  | nil => exact ⟨hd, rfl⟩
  | cons op ops ih =>
    have hop := hpreps op (List.mem_cons_self ..)
    have hops := fun o ho => hpreps o (List.mem_cons_of_mem op ho)
    cases ms with
    | nil =>
      have h0 := hstep1 op 0 st1 st2 rec hop hd
      have h1 : (stepOpIBM sec op st1 rec).1 ^^^ (stepOp sec op st2 rec).1 =
          (stepWithMaskIBM sec op 0 st1 rec).1 ^^^ (stepWithMask sec op 0 st2 rec).1 := by
        rcases hop with ⟨j, n, _, rfl⟩ | ⟨j, n, _, rfl⟩ <;> simp [stepWithMaskIBM, stepWithMask, opFaultBefore]
      have h2 : (stepOpIBM sec op st1 rec).2 = (stepOp sec op st2 rec).2 := by
        rcases hop with ⟨j, n, _, rfl⟩ | ⟨j, n, _, rfl⟩ <;> cases sec <;> rfl
      simp only [execFwdIBM, execFwd, h2]
      exact ih hops [] _ _ _ (h1 ▸ h0.1)
    | cons m ms =>
      have h1 := hstep1 op m st1 st2 rec hop hd
      simp only [execFwdIBM, execFwd, h1.2]
      exact ih hops ms _ _ _ h1.1

private theorem measZ_list_preserves_eq (sec : Sector) (ops : List Op)
    (hmeas : ∀ op ∈ ops, ∃ j b n, j < 36 ∧ op = Op.measZ j b n)
    (ms : List Nat) (st1 st2 rec : Nat)
    (hclean : sec = Sector.X → ∀ j < 36, (st1 ^^^ st2).testBit (zAncWire j) = false) :
    (execFwdIBM sec ops ms st1 rec).1 ^^^ (execFwd sec ops ms st2 rec).1 = st1 ^^^ st2 ∧
    (execFwdIBM sec ops ms st1 rec).2 = (execFwd sec ops ms st2 rec).2 := by
  have hstep1 : ∀ (op : Op) (m s1 s2 r : Nat),
      (∃ j b n, j < 36 ∧ op = Op.measZ j b n) →
      (sec = Sector.X → ∀ j < 36, (s1 ^^^ s2).testBit (zAncWire j) = false) →
      (stepWithMaskIBM sec op m s1 r).1 ^^^ (stepWithMask sec op m s2 r).1 = s1 ^^^ s2 ∧
      (stepWithMaskIBM sec op m s1 r).2 = (stepWithMask sec op m s2 r).2 := by
    intro op m s1 s2 r hop hc
    have hmx : (s1 ^^^ m) ^^^ (s2 ^^^ m) = s1 ^^^ s2 := by
      simp [Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]
    rcases hop with ⟨j, b, n, hj, rfl⟩
    simp only [stepWithMaskIBM, stepWithMask, opFaultBefore, ↓reduceIte, stepOpIBM, stepOp]
    cases sec with
    | X =>
      have h0 := hc rfl j hj
      rw [Nat.testBit_xor] at h0
      have heq : s1.testBit (zAncWire j) = s2.testBit (zAncWire j) := by
        cases h1 : s1.testBit (zAncWire j) <;> cases h2 : s2.testBit (zAncWire j) <;> simp_all
      have htb : (s1 ^^^ m).testBit (zAncWire j) = (s2 ^^^ m).testBit (zAncWire j) := by
        simp [Nat.testBit_xor, heq]
      simp [hmx, htb]
    | Z => exact ⟨hmx, rfl⟩
  induction ops generalizing ms st1 st2 rec with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    have hop := hmeas op (List.mem_cons_self ..)
    have hops := fun o ho => hmeas o (List.mem_cons_of_mem op ho)
    cases ms with
    | nil =>
      have h0 := hstep1 op 0 st1 st2 rec hop hclean
      have hst : (stepOpIBM sec op st1 rec).1 ^^^ (stepOp sec op st2 rec).1 = st1 ^^^ st2 := by
        rcases hop with ⟨j, b, n, _, rfl⟩; simpa [stepWithMaskIBM, stepWithMask, opFaultBefore] using h0.1
      have hrec : (stepOpIBM sec op st1 rec).2 = (stepOp sec op st2 rec).2 := by
        rcases hop with ⟨j, b, n, _, rfl⟩; simpa [stepWithMaskIBM, stepWithMask, opFaultBefore] using h0.2
      simp only [execFwdIBM, execFwd, hrec]
      have hnext := ih hops [] (stepOpIBM sec op st1 rec).1 (stepOp sec op st2 rec).1 (stepOp sec op st2 rec).2 (by rw [hst]; exact hclean)
      exact ⟨hnext.1.trans hst, hnext.2⟩
    | cons m ms =>
      have h1 := hstep1 op m st1 st2 rec hop hclean
      simp only [execFwdIBM, execFwd, h1.2]
      have hnext := ih hops ms (stepWithMaskIBM sec op m st1 rec).1 (stepWithMask sec op m st2 rec).1 (stepWithMask sec op m st2 rec).2 (by rw [h1.1]; exact hclean)
      exact ⟨hnext.1.trans h1.1, hnext.2⟩

private theorem measX_list_preserves_eq (sec : Sector) (ops : List Op)
    (hmeas : ∀ op ∈ ops, ∃ j b n, j < 36 ∧ op = Op.measX j b n)
    (ms : List Nat) (st1 st2 rec : Nat)
    (hclean : sec = Sector.Z → ∀ j < 36, (st1 ^^^ st2).testBit (xAncWire j) = false) :
    (execFwdIBM sec ops ms st1 rec).1 ^^^ (execFwd sec ops ms st2 rec).1 = st1 ^^^ st2 ∧
    (execFwdIBM sec ops ms st1 rec).2 = (execFwd sec ops ms st2 rec).2 := by
  have hstep1 : ∀ (op : Op) (m s1 s2 r : Nat),
      (∃ j b n, j < 36 ∧ op = Op.measX j b n) →
      (sec = Sector.Z → ∀ j < 36, (s1 ^^^ s2).testBit (xAncWire j) = false) →
      (stepWithMaskIBM sec op m s1 r).1 ^^^ (stepWithMask sec op m s2 r).1 = s1 ^^^ s2 ∧
      (stepWithMaskIBM sec op m s1 r).2 = (stepWithMask sec op m s2 r).2 := by
    intro op m s1 s2 r hop hc
    have hmx : (s1 ^^^ m) ^^^ (s2 ^^^ m) = s1 ^^^ s2 := by
      simp [Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]
    rcases hop with ⟨j, b, n, hj, rfl⟩
    simp only [stepWithMaskIBM, stepWithMask, opFaultBefore, ↓reduceIte, stepOpIBM, stepOp]
    cases sec with
    | X => exact ⟨hmx, rfl⟩
    | Z =>
      have h0 := hc rfl j hj
      rw [Nat.testBit_xor] at h0
      have heq : s1.testBit (xAncWire j) = s2.testBit (xAncWire j) := by
        cases h1 : s1.testBit (xAncWire j) <;> cases h2 : s2.testBit (xAncWire j) <;> simp_all
      have htb : (s1 ^^^ m).testBit (xAncWire j) = (s2 ^^^ m).testBit (xAncWire j) := by
        simp [Nat.testBit_xor, heq]
      simp [hmx, htb]
  induction ops generalizing ms st1 st2 rec with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    have hop := hmeas op (List.mem_cons_self ..)
    have hops := fun o ho => hmeas o (List.mem_cons_of_mem op ho)
    cases ms with
    | nil =>
      have h0 := hstep1 op 0 st1 st2 rec hop hclean
      have hst : (stepOpIBM sec op st1 rec).1 ^^^ (stepOp sec op st2 rec).1 = st1 ^^^ st2 := by
        rcases hop with ⟨j, b, n, _, rfl⟩; simpa [stepWithMaskIBM, stepWithMask, opFaultBefore] using h0.1
      have hrec : (stepOpIBM sec op st1 rec).2 = (stepOp sec op st2 rec).2 := by
        rcases hop with ⟨j, b, n, _, rfl⟩; simpa [stepWithMaskIBM, stepWithMask, opFaultBefore] using h0.2
      simp only [execFwdIBM, execFwd, hrec]
      have hnext := ih hops [] (stepOpIBM sec op st1 rec).1 (stepOp sec op st2 rec).1 (stepOp sec op st2 rec).2 (by rw [hst]; exact hclean)
      exact ⟨hnext.1.trans hst, hnext.2⟩
    | cons m ms =>
      have h1 := hstep1 op m st1 st2 rec hop hclean
      simp only [execFwdIBM, execFwd, h1.2]
      have hnext := ih hops ms (stepWithMaskIBM sec op m st1 rec).1 (stepWithMask sec op m st2 rec).1 (stepWithMask sec op m st2 rec).2 (by rw [h1.1]; exact hclean)
      exact ⟨hnext.1.trans h1.1, hnext.2⟩

private theorem execFwd_stripNoise_cnot_idle (sec : Sector) (ops : List Op) (st rec : Nat) :
    execFwd sec ops [] st rec =
    execFwd sec (ops.filterMap fun o => match o with | .cnot c t _ => some (.cnot c t false) | .idle _ _ => none | o => some o) [] st rec := by
  induction ops generalizing st rec with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | cnot c t n =>
      simp only [List.filterMap_cons, execFwd]
      have hstep : stepOp sec (Op.cnot c t n) st rec = stepOp sec (Op.cnot c t false) st rec := by
        cases sec <;> rfl
      rw [hstep]; exact ih _ _
    | idle q n =>
      simp only [List.filterMap_cons, execFwd, stepOp]
      exact ih st rec
    | prepX _ _ | prepZ _ _ | measX _ _ _ | measZ _ _ _ =>
      simp only [List.filterMap_cons, execFwd]
      exact ih _ _

/-- Any list of `cnot (xAncWire _) (dataWire _)` and `idle` ops never modifies `zAncWire` bits in `Sector.X`. -/
private theorem cnotX_idle_preserves_zAnc (ops : List Op)
    (h : ∀ op ∈ ops, (∃ j q n, q < 72 ∧ op = Op.cnot (xAncWire j) (dataWire q) n) ∨ (∃ q n, op = Op.idle q n))
    (st rec : Nat) (j : Nat) :
    (execFwd Sector.X ops [] st rec).1.testBit (zAncWire j) = st.testBit (zAncWire j) := by
  induction ops generalizing st rec with
  | nil => rfl
  | cons op ops ih =>
    have hop := h op (List.mem_cons_self ..)
    have hops := fun o ho => h o (List.mem_cons_of_mem op ho)
    rcases hop with ⟨k, q, n, hq, rfl⟩ | ⟨q, n, rfl⟩
    · simp only [execFwd, stepOp]
      rw [ih hops]
      cases st.testBit (xAncWire k)
      · rfl
      · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft]
        have hlt : ¬ dataWire q ≥ zAncWire j := by simp [dataWire, zAncWire]; omega
        have hsub : zAncWire j - dataWire q ≠ 0 := by simp [dataWire, zAncWire]; omega
        have hle : dataWire q ≤ zAncWire j := by simp [dataWire, zAncWire]; omega
        cases hm : zAncWire j - dataWire q with
        | zero => exact absurd hm hsub
        | succ t => simp [hle, Nat.testBit_succ]
    · simp only [execFwd, stepOp]; exact ih hops st rec

/-- Helper: on any block with no `prep` and no `meas`, `execFwdIBM` and `execFwd` agree on `rec`
    and their state difference evolves via noiseless `execFwd sec ops [] (s1 ^^^ s2) 0`. -/
private theorem cnotIdle_diff (sec : Sector) (ops : List Op)
    (honly : ∀ op ∈ ops, (∃ c t n, op = Op.cnot c t n) ∨ (∃ q n, op = Op.idle q n))
    (ms : List Nat) (s1 s2 r : Nat) :
    (execFwdIBM sec ops ms s1 r).1 ^^^ (execFwd sec ops ms s2 r).1 =
      (execFwd sec ops [] (s1 ^^^ s2) 0).1 ∧
    (execFwdIBM sec ops ms s1 r).2 = (execFwd sec ops ms s2 r).2 := by
  have hno_prep : ∀ op ∈ ops, match sec, op with | .X, .prepX _ _ => False | .Z, .prepZ _ _ => False | _, _ => True := by
    intro op hop; rcases honly op hop with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases sec <;> trivial
  have hno_meas : ∀ op ∈ ops, match op with | .measX _ _ _ | .measZ _ _ _ => False | _ => True := by
    intro op hop; rcases honly op hop with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  rw [execFwdIBM_eq_execFwd_of_no_same_prep sec ops hno_prep ms s1 r]
  have hxor := execFwd_xor sec ops ms ms s1 r s2 r
  have hxm_self : ∀ xs : List Nat, xorMasks xs xs = xs.map (fun _ => 0) := by
    intro xs; induction xs with | nil => rfl | cons x xs ih => simp [xorMasks, ih]
  have hex_zeros : ∀ (ops' : List Op) (zs : List Nat) (st rc : Nat),
      (∀ z ∈ zs, z = 0) → execFwd sec ops' zs st rc = execFwd sec ops' [] st rc := by
    intro ops'; induction ops' with
    | nil => intro _ _ _ _; rfl
    | cons op ops' ih =>
      intro zs st rc hz
      cases zs with
      | nil => rfl
      | cons z zs =>
        have hz0 : z = 0 := hz z (List.mem_cons_self ..)
        have hzs : ∀ w ∈ zs, w = 0 := fun w hw => hz w (List.mem_cons_of_mem z hw)
        subst hz0; simp only [execFwd, stepWithMask]
        have hs : (if opFaultBefore op = true then stepOp sec op (st ^^^ 0) rc
                   else ((stepOp sec op st rc).1 ^^^ 0, (stepOp sec op st rc).2)) = stepOp sec op st rc := by
          cases opFaultBefore op <;> simp
        rw [hs]; exact ih zs _ _ hzs
  rw [hxm_self, Nat.xor_self, hex_zeros ops _ _ _ (by intro z hz; simp only [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; rfl)] at hxor
  refine ⟨(congrArg Prod.fst hxor).symm, ?_⟩
  have hr0 : (execFwd sec ops ms s1 r).2 ^^^ (execFwd sec ops ms s2 r).2 = 0 := by
    have := (congrArg Prod.snd hxor).symm
    rw [execFwd_no_meas_rec0 sec ops (s1 ^^^ s2) hno_meas] at this
    exact this
  apply Nat.eq_of_testBit_eq; intro i
  have hb := congrArg (fun n => n.testBit i) hr0
  rw [Nat.testBit_xor, Nat.zero_testBit] at hb
  cases h1 : (execFwd sec ops ms s1 r).2.testBit i <;>
  cases h2 : (execFwd sec ops ms s2 r).2.testBit i <;> simp_all

private theorem ibmCycle_preserves_ResetDiffInv (sec : Sector) (sched : Schedule)
    (hval : sched.isValidCnotFlow = true) (cyc : Nat) (noisy : Bool)
    (ms : List Nat) (st1 st2 rec : Nat) (hd : ResetDiffInv sec (st1 ^^^ st2)) :
    ResetDiffInv sec ((execFwdIBM sec (ibmCycle sched cyc noisy) ms st1 rec).1 ^^^
                      (execFwd sec (ibmCycle sched cyc noisy) ms st2 rec).1) ∧
    (execFwdIBM sec (ibmCycle sched cyc noisy) ms st1 rec).2 =
    (execFwd sec (ibmCycle sched cyc noisy) ms st2 rec).2 := by
  let pPrepX := (List.range 36).map (fun j => Op.prepX j noisy)
  let s0_cnotZ := match sched.sZ 0 with
    | none => []
    | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy)
  let busy0 := match sched.sZ 0 with
    | none => []
    | some d => (List.range 36).map (fun j => zNb j d)
  let s0_idle := (List.range 72).filter (fun q => !busy0.contains q) |>.map (fun q => Op.idle q noisy)
  let s15 := ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).flatMap fun t =>
    let cx := match sched.sX t with
      | none => []
      | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy)
    let cz := match sched.sZ t with
      | none => []
      | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy)
    cx ++ cz
  let pBody1 := s0_cnotZ ++ s0_idle ++ s15
  let pMeasZ := (List.range 36).map (fun j => Op.measZ j (36 * cyc + j) noisy)
  let s6_cnotX := match sched.sX 6 with
    | none => []
    | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy)
  let busy6 := match sched.sX 6 with
    | none => []
    | some d => (List.range 36).map (fun j => xNb j d)
  let s6_idle := (List.range 72).filter (fun q => !busy6.contains q) |>.map (fun q => Op.idle q noisy)
  let s7_idle := (List.range 72).map (fun q => Op.idle q noisy)
  let pBody2 := s6_cnotX ++ s6_idle ++ s7_idle
  let pMeasX := (List.range 36).map (fun j => Op.measX j (36 * cyc + j) noisy)
  let pPrepZ := (List.range 36).map (fun j => Op.prepZ j noisy)
  have hcyc_eq : ibmCycle sched cyc noisy =
      pPrepX ++ (pBody1 ++ (pMeasZ ++ (pBody2 ++ (pMeasX ++ pPrepZ)))) := by
    unfold ibmCycle
    dsimp only [pPrepX, pBody1, pMeasZ, pBody2, pMeasX, pPrepZ,
      s0_cnotZ, busy0, s0_idle, s15, s6_cnotX, busy6, s6_idle, s7_idle]
    simp only [List.append_assoc]
    rfl
  rw [hcyc_eq]
  -- Step 1: pPrepX
  rw [execFwdIBM_append_sv, execFwd_append_sv]
  dsimp only
  have h1 := prepList_preserves_ResetDiffInv sec pPrepX (by
    intro op hop; simp only [pPrepX, List.mem_map, List.mem_range] at hop
    rcases hop with ⟨j, hj, rfl⟩; exact Or.inl ⟨j, noisy, hj, rfl⟩)
    (ms.take pPrepX.length) st1 st2 rec hd
  let m1_ibm := execFwdIBM sec pPrepX (ms.take pPrepX.length) st1 rec
  let m1_lean := execFwd sec pPrepX (ms.take pPrepX.length) st2 rec
  have hm1_rec : m1_ibm.2 = m1_lean.2 := h1.2
  rw [hm1_rec]
  -- Step 2: pBody1
  rw [execFwdIBM_append_sv, execFwd_append_sv]
  dsimp only
  have hb1_only : ∀ op ∈ pBody1, (∃ c t n, op = Op.cnot c t n) ∨ (∃ q n, op = Op.idle q n) := by
    intro op hop
    simp only [pBody1, List.mem_append, List.mem_map, List.mem_flatMap, s0_cnotZ, s0_idle, s15] at hop
    rcases hop with (h0 | h0i) | h15
    · cases hsz : sched.sZ 0 with
      | none => rw [hsz] at h0; simp at h0
      | some _ => rw [hsz] at h0; simp only [List.mem_map] at h0; rcases h0 with ⟨_, _, rfl⟩; exact Or.inl ⟨_, _, _, rfl⟩
    · rcases h0i with ⟨_, _, rfl⟩; exact Or.inr ⟨_, _, rfl⟩
    · rcases h15 with ⟨t, _, ht⟩
      rcases ht with hx | hz
      · cases hsx : sched.sX t with
        | none => rw [hsx] at hx; simp at hx
        | some _ => rw [hsx] at hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact Or.inl ⟨_, _, _, rfl⟩
      · cases hsz : sched.sZ t with
        | none => rw [hsz] at hz; simp at hz
        | some _ => rw [hsz] at hz; simp only [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact Or.inl ⟨_, _, _, rfl⟩
  have hb2_only : ∀ op ∈ pBody2, (∃ c t n, op = Op.cnot c t n) ∨ (∃ q n, op = Op.idle q n) := by
    intro op hop
    simp only [pBody2, List.mem_append, List.mem_map, s6_cnotX, s6_idle, s7_idle] at hop
    rcases hop with (h6 | h6i) | h7i
    · cases hsx : sched.sX 6 with
      | none => rw [hsx] at h6; simp at h6
      | some _ => rw [hsx] at h6; simp only [List.mem_map] at h6; rcases h6 with ⟨_, _, rfl⟩; exact Or.inl ⟨_, _, _, rfl⟩
    · rcases h6i with ⟨_, _, rfl⟩; exact Or.inr ⟨_, _, rfl⟩
    · rcases h7i with ⟨_, _, rfl⟩; exact Or.inr ⟨_, _, rfl⟩
  have hb2_zAnc : ∀ op ∈ pBody2, (∃ j q n, q < 72 ∧ op = Op.cnot (xAncWire j) (dataWire q) n) ∨ (∃ q n, op = Op.idle q n) := by
    have hxNb_lt72 : ∀ j d, j < 36 → d < 6 → xNb j d < 72 := by
      have hall : allRange 36 (fun j => allRange 6 (fun d => decide (xNb j d < 72))) = true := by decide +kernel
      intro j d hj hd; exact of_decide_eq_true (allRange_sound 6 _ (allRange_sound 36 _ hall j hj) d hd)
    intro op hop
    simp only [pBody2, List.mem_append, List.mem_map, List.mem_range, s6_cnotX, s6_idle, s7_idle] at hop
    rcases hop with (h6 | h6i) | h7i
    · cases hsx : sched.sX 6 with
      | none => rw [hsx] at h6; simp at h6
      | some d =>
        rw [hsx] at h6; simp only [List.mem_map, List.mem_range] at h6
        rcases h6 with ⟨j, hj, rfl⟩
        have hlt : xNb j d < 72 := by
          unfold xNb; dsimp only; split <;> (unfold dataIdx; omega)
        exact Or.inl ⟨j, xNb j d, noisy, hlt, rfl⟩
    · rcases h6i with ⟨_, _, rfl⟩; exact Or.inr ⟨_, _, rfl⟩
    · rcases h7i with ⟨_, _, rfl⟩; exact Or.inr ⟨_, _, rfl⟩
  have hbody_filter :
      ((pBody1 ++ pBody2).filterMap fun o : Op => match o with | Op.cnot c t _ => some (Op.cnot c t false) | Op.idle _ _ => none | o => some o) =
      ibmCycleCnots sched := by
    let fm : Op → Option Op := fun o => match o with | Op.cnot c t _ => some (Op.cnot c t false) | Op.idle _ _ => none | o => some o
    have hfm_idle : ∀ xs : List Nat, (xs.map (fun q => Op.idle q noisy)).filterMap fm = [] := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simpa [fm] using ih
    have hfm_cnot : ∀ (f : Nat → Nat × Nat),
        ((List.range 36).map (fun j => Op.cnot (f j).1 (f j).2 noisy)).filterMap fm =
        (List.range 36).map (fun j => Op.cnot (f j).1 (f j).2 false) := by
      intro f
      have : ∀ xs : List Nat,
          (xs.map (fun j => Op.cnot (f j).1 (f j).2 noisy)).filterMap fm =
          xs.map (fun j => Op.cnot (f j).1 (f j).2 false) := by
        intro xs; induction xs with | nil => rfl | cons x xs ih => simpa [fm] using ih
      exact this (List.range 36)
    have hfm_optZ : ∀ opt : Option Nat,
        ((match opt with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy)).filterMap fm) =
        (match opt with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false)) := by
      intro opt; cases opt with
      | none => rfl
      | some d => exact hfm_cnot (fun j => (dataWire (zNb j d), zAncWire j))
    have hfm_optX : ∀ opt : Option Nat,
        ((match opt with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy)).filterMap fm) =
        (match opt with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)) := by
      intro opt; cases opt with
      | none => rfl
      | some d => exact hfm_cnot (fun j => (xAncWire j, dataWire (xNb j d)))
    have hfm_flatMap : ∀ (ts : List (Fin 7)),
        ((ts.flatMap fun t =>
          (match sched.sX t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy)) ++
          (match sched.sZ t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy))).filterMap fm) =
        (ts.flatMap fun t =>
          (match sched.sX t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)) ++
          (match sched.sZ t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false))) := by
      intro ts; induction ts with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.filterMap_append, hfm_optX, hfm_optZ, ih]
    change (pBody1 ++ pBody2).filterMap fm = ibmCycleCnots sched
    unfold ibmCycleCnots
    dsimp only [pBody1, pBody2, s0_cnotZ, s0_idle, s15, s6_cnotX, s6_idle, s7_idle]
    simp only [List.filterMap_append, hfm_optZ, hfm_optX, hfm_idle, hfm_flatMap, List.append_nil, List.nil_append]
  have h2 := cnotIdle_diff sec pBody1 hb1_only ((ms.drop pPrepX.length).take pBody1.length) m1_ibm.1 m1_lean.1 m1_lean.2
  let m2_ibm := execFwdIBM sec pBody1 ((ms.drop pPrepX.length).take pBody1.length) m1_ibm.1 m1_lean.2
  let m2_lean := execFwd sec pBody1 ((ms.drop pPrepX.length).take pBody1.length) m1_lean.1 m1_lean.2
  have hm2_rec : m2_ibm.2 = m2_lean.2 := h2.2
  rw [hm2_rec]
  have hfull_eq : execFwd sec pBody2 [] (execFwd sec pBody1 [] (m1_ibm.1 ^^^ m1_lean.1) 0).1 0 =
      execFwd sec (ibmCycleCnots sched) [] (m1_ibm.1 ^^^ m1_lean.1) 0 := by
    have hr0 := execFwd_no_meas_rec0 sec pBody1 (m1_ibm.1 ^^^ m1_lean.1) (fun op hop => by
      rcases hb1_only op hop with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
    have happ := execFwd_append_sv sec pBody1 pBody2 [] (m1_ibm.1 ^^^ m1_lean.1) 0
    simp only [List.take_nil, List.drop_nil, hr0] at happ
    rw [← happ, execFwd_stripNoise_cnot_idle, hbody_filter]
  have hcnots := cnots_preserve_ResetDiffInv sec sched hval (m1_ibm.1 ^^^ m1_lean.1) h1.1
  -- Step 3: pMeasZ
  rw [execFwdIBM_append_sv, execFwd_append_sv]
  dsimp only
  have h3 := measZ_list_preserves_eq sec pMeasZ (by
    intro op hop; simp only [pMeasZ, List.mem_map, List.mem_range] at hop
    rcases hop with ⟨j, hj, rfl⟩; exact ⟨j, 36 * cyc + j, noisy, hj, rfl⟩)
    (((ms.drop pPrepX.length).drop pBody1.length).take pMeasZ.length) m2_ibm.1 m2_lean.1 m2_lean.2 (by
      intro hsecX j hj
      subst hsecX
      rw [h2.1]
      have hp := cnotX_idle_preserves_zAnc pBody2 hb2_zAnc (execFwd Sector.X pBody1 [] (m1_ibm.1 ^^^ m1_lean.1) 0).1 0 j
      rw [← hp, hfull_eq]
      exact hcnots.1.2.1 j hj)
  let m3_ibm := execFwdIBM sec pMeasZ (((ms.drop pPrepX.length).drop pBody1.length).take pMeasZ.length) m2_ibm.1 m2_lean.2
  let m3_lean := execFwd sec pMeasZ (((ms.drop pPrepX.length).drop pBody1.length).take pMeasZ.length) m2_lean.1 m2_lean.2
  have hm3_rec : m3_ibm.2 = m3_lean.2 := h3.2
  rw [hm3_rec]
  -- Step 4: pBody2
  rw [execFwdIBM_append_sv, execFwd_append_sv]
  dsimp only
  have h4 := cnotIdle_diff sec pBody2 hb2_only
    ((((ms.drop pPrepX.length).drop pBody1.length).drop pMeasZ.length).take pBody2.length) m3_ibm.1 m3_lean.1 m3_lean.2
  let m4_ibm := execFwdIBM sec pBody2 ((((ms.drop pPrepX.length).drop pBody1.length).drop pMeasZ.length).take pBody2.length) m3_ibm.1 m3_lean.2
  let m4_lean := execFwd sec pBody2 ((((ms.drop pPrepX.length).drop pBody1.length).drop pMeasZ.length).take pBody2.length) m3_lean.1 m3_lean.2
  have hm4_rec : m4_ibm.2 = m4_lean.2 := h4.2
  rw [hm4_rec]
  have h4_inv : ResetDiffInv sec (m4_ibm.1 ^^^ m4_lean.1) := by
    dsimp only [m4_ibm, m4_lean]
    rw [h4.1, h3.1, h2.1, hfull_eq]; exact hcnots.1
  -- Step 5: pMeasX
  rw [execFwdIBM_append_sv, execFwd_append_sv]
  dsimp only
  have h5 := measX_list_preserves_eq sec pMeasX (by
    intro op hop; simp only [pMeasX, List.mem_map, List.mem_range] at hop
    rcases hop with ⟨j, hj, rfl⟩; exact ⟨j, 36 * cyc + j, noisy, hj, rfl⟩)
    (((((ms.drop pPrepX.length).drop pBody1.length).drop pMeasZ.length).drop pBody2.length).take pMeasX.length)
    m4_ibm.1 m4_lean.1 m4_lean.2 (by intro hsecZ j hj; subst hsecZ; exact h4_inv.2.1 j hj)
  rw [h5.2]
  -- Step 6: pPrepZ
  exact prepList_preserves_ResetDiffInv sec pPrepZ (by
    intro op hop; simp only [pPrepZ, List.mem_map, List.mem_range] at hop
    rcases hop with ⟨j, hj, rfl⟩; exact Or.inr ⟨j, noisy, hj, rfl⟩)
    (((((ms.drop pPrepX.length).drop pBody1.length).drop pMeasZ.length).drop pBody2.length).drop pMeasX.length)
    _ _ _ (h5.1 ▸ h4_inv)

/-- **Reset-Convention Equivalence Modulo Stabilizers (Astra Audit Fix #3):**
    For ANY round count `R : Nat`, ANY valid schedule `sched` (`sched.isValidCnotFlow = true`),
    BOTH sectors `sec ∈ {X, Z}`, and ANY physical fault history `hist : List PhysFault` on
    `ibmBB72CircuitR R sched`:
    1. IBM `decoder_setup.py`'s basis-specific reset (`execFwdIBM`) and Lean's two-sector reset
       clearing (`execFwd`) produce the **IDENTICAL** raw measurement record (`recIBM = recLean`)
       and therefore **IDENTICAL** sparsified detectors!
    2. Their final 72-bit data errors have **IDENTICAL** logical-operator parities (`lzLogical` / `lxLogical`)!
    3. Their final 72-bit data errors differ strictly by an element of the **stabilizer group**
       (`InRowSpan hxIndepRows` in `Sector.X`, `InRowSpan hzIndepRows` in `Sector.Z`)! -/
theorem ibm_reset_equiv_mod_stabilizers (R : Nat) (sec : Sector) (sched : Schedule)
    (hval : sched.isValidCnotFlow = true) (hist : List PhysFault) :
    let ops := ibmBB72CircuitR R sched
    let ms := List.zipWith (opFaultMask sec) ops hist
    let rIBM := execFwdIBM sec ops ms 0 0
    let rLean := execFwd sec ops ms 0 0
    rIBM.2 = rLean.2 ∧
    let dDiff := (rIBM.1 &&& ((1 <<< 72) - 1)) ^^^ (rLean.1 &&& ((1 <<< 72) - 1))
    match sec with
    | .X =>
      lzLogical (rIBM.1 &&& ((1 <<< 72) - 1)) = lzLogical (rLean.1 &&& ((1 <<< 72) - 1)) ∧
      InRowSpan hxIndepRows dDiff
    | .Z =>
      lxLogical (rIBM.1 &&& ((1 <<< 72) - 1)) = lxLogical (rLean.1 &&& ((1 <<< 72) - 1)) ∧
      InRowSpan hzIndepRows dDiff := by
  intro ops ms rIBM rLean
  have hcycles : ∀ (cs : List (Nat × Bool)) (ms' : List Nat) (s1 s2 r : Nat),
      ResetDiffInv sec (s1 ^^^ s2) →
      let cOps := cs.flatMap (fun p => ibmCycle sched p.1 p.2)
      ResetDiffInv sec ((execFwdIBM sec cOps ms' s1 r).1 ^^^ (execFwd sec cOps ms' s2 r).1) ∧
      (execFwdIBM sec cOps ms' s1 r).2 = (execFwd sec cOps ms' s2 r).2 := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ h; exact ⟨h, rfl⟩
    | cons p cs ih =>
      intro ms' s1 s2 r h
      simp only [List.flatMap_cons]
      rw [execFwdIBM_append_sv, execFwd_append_sv]
      dsimp only
      have h1 := ibmCycle_preserves_ResetDiffInv sec sched hval p.1 p.2 (ms'.take (ibmCycle sched p.1 p.2).length) s1 s2 r h
      rw [h1.2]
      exact ih (ms'.drop (ibmCycle sched p.1 p.2).length) _ _ _ h1.1
  have hops_eq : ops = (((List.range R).map (fun c => (c, true))) ++ [(R, false), (R + 1, false)]).flatMap
      (fun p => ibmCycle sched p.1 p.2) := by
    dsimp only [ops]; unfold ibmBB72CircuitR
    simp only [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hmain := hcycles (((List.range R).map (fun c => (c, true))) ++ [(R, false), (R + 1, false)]) ms 0 0 0 (ResetDiffInv_zero sec)
  rw [← hops_eq] at hmain
  refine ⟨hmain.2, ?_⟩
  have hdiff_eq : ((rIBM.1 &&& ((1 <<< 72) - 1)) ^^^ (rLean.1 &&& ((1 <<< 72) - 1))) =
      ((rIBM.1 ^^^ rLean.1) &&& ((1 <<< 72) - 1)) := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases ((1 <<< 72) - 1).testBit i <;> simp
  have hdiff_lt72 : ((rIBM.1 ^^^ rLean.1) &&& ((1 <<< 72) - 1)) < 2 ^ 72 := by
    have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [h1shl72, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  cases sec with
  | X =>
    have hinv := hmain.1
    rw [hdiff_eq]
    refine ⟨?_, hzSyndrome_zero_lzLogical_zero_in_hxRowSpan _ hdiff_lt72 hinv.2.2.1 hinv.2.2.2⟩
    have h0 : lzLogical (rIBM.1 &&& ((1 <<< 72) - 1)) ^^^ lzLogical (rLean.1 &&& ((1 <<< 72) - 1)) = 0 := by
      rw [← lzLogical_xor, hdiff_eq]; exact hinv.2.2.2
    apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => n.testBit i) h0
    rw [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases h1 : (lzLogical (rIBM.1 &&& ((1 <<< 72) - 1))).testBit i <;>
    cases h2 : (lzLogical (rLean.1 &&& ((1 <<< 72) - 1))).testBit i <;> simp_all
  | Z =>
    have hinv := hmain.1
    rw [hdiff_eq]
    refine ⟨?_, hxSyndrome_zero_lxLogical_zero_in_hzRowSpan _ hdiff_lt72 hinv.2.2.1 hinv.2.2.2⟩
    have h0 : lxLogical (rIBM.1 &&& ((1 <<< 72) - 1)) ^^^ lxLogical (rLean.1 &&& ((1 <<< 72) - 1)) = 0 := by
      rw [← lxLogical_xor, hdiff_eq]; exact hinv.2.2.2
    apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => n.testBit i) h0
    rw [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases h1 : (lxLogical (rIBM.1 &&& ((1 <<< 72) - 1))).testBit i <;>
    cases h2 : (lxLogical (rLean.1 &&& ((1 <<< 72) - 1))).testBit i <;> simp_all

end BB72CircuitDistance
