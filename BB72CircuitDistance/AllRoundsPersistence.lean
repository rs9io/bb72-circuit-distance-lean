/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
**All-Rounds Persistence Theorem (`∀ R : Nat`, `d_circ(BB72, R) = 6`):**
Machine-checked Lean 4 proof that for EVERY round count `R : Nat`, IBM's pinned
`sbravyi/BivariateBicycleCodes@fa77e33` BB72 syndrome-extraction circuit
(`R` noisy cycles + 2 noiseless tail cycles) has exact circuit distance `≥ 6`
in BOTH X-error (Z-memory) and Z-error (X-memory) sectors, and every silent
weight `≤ 5` fault history leaves a pure stabilizer error (`InRowSpan`).
Proof method: 2-cycle sparsified detector locality + `PairTrie` weight `≤ 4`
exclusion + cycle-translation embedding of connected weight-5 clusters into `R = 6`.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore
import BB72CircuitDistance.SectorXCert
import BB72CircuitDistance.SectorZCert
import BB72CircuitDistance.StimParser
import BB72CircuitDistance.ScheduleValidity

namespace BB72CircuitDistance

private def shiftOpMeas (off : Nat) : Op → Op
  | .measX j bit n => .measX j (off + bit) n
  | .measZ j bit n => .measZ j (off + bit) n
  | o => o

private theorem ibmCycle_shift_map (sched : Schedule) (cyc : Nat) (noisy : Bool) :
    ibmCycle sched cyc noisy = (ibmCycle sched 0 noisy).map (shiftOpMeas (36 * cyc)) := by
  have hZ0 : (match sched.sZ 0 with
    | none => []
    | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)) =
    List.map (shiftOpMeas (36 * cyc)) (match sched.sZ 0 with
    | none => []
    | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)) := by
    cases sched.sZ 0 <;> simp [shiftOpMeas]
  have hX6 : (match sched.sX 6 with
    | none => []
    | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) =
    List.map (shiftOpMeas (36 * cyc)) (match sched.sX 6 with
    | none => []
    | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) := by
    cases sched.sX 6 <;> simp [shiftOpMeas]
  have h15 : ∀ t : Fin 7,
    ((match sched.sX t with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
     (match sched.sZ t with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36))) =
    List.map (shiftOpMeas (36 * cyc))
    ((match sched.sX t with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
     (match sched.sZ t with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36))) := by
    intro t; rw [List.map_append]; congr 1
    · cases sched.sX t <;> simp [shiftOpMeas]
    · cases sched.sZ t <;> simp [shiftOpMeas]
  have h15_eq : List.flatMap (fun t =>
    (match sched.sX t with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
     (match sched.sZ t with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)))
    ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)) =
    List.map (shiftOpMeas (36 * cyc)) (List.flatMap (fun t =>
    (match sched.sX t with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
     (match sched.sZ t with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)))
    ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7))) := by
    rw [List.map_flatMap]; congr 1; funext t; exact h15 t
  have hcongr : ∀ {α} {a1 a2 b1 b2 : List α}, a1 = a2 → b1 = b2 → a1 ++ b1 = a2 ++ b2 :=
    fun h1 h2 => by rw [h1, h2]
  unfold ibmCycle
  simp only [List.map_append]
  repeat (apply hcongr)
  all_goals first | exact hZ0 | exact hX6 | exact h15_eq | simp [shiftOpMeas]

private theorem hzSyndrome_zero_ar : hzSyndrome 0 = 0 := by decide +kernel
private theorem hxSyndrome_zero_ar : hxSyndrome 0 = 0 := by decide +kernel

private theorem lt_two_pow_of_testBit_false (n k : Nat)
    (h : ∀ i, k ≤ i → n.testBit i = false) : n < 2 ^ k := by
  have hmod : n = n % 2 ^ k := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · simp [hi]
    · simp [hi, h i (by omega)]
  rw [hmod]; exact Nat.mod_lt n (Nat.pow_pos (by omega))

private def sectorSyn (sec : Sector) (x : Nat) : Nat :=
  match sec with | .X => hzSyndrome x | .Z => hxSyndrome x

private theorem sectorSyn_zero (sec : Sector) : sectorSyn sec 0 = 0 := by
  cases sec
  · exact hzSyndrome_zero_ar
  · exact hxSyndrome_zero_ar

private theorem sectorSyn_xor (sec : Sector) (a b : Nat) :
    sectorSyn sec (a ^^^ b) = sectorSyn sec a ^^^ sectorSyn sec b := by
  cases sec with
  | X =>
    apply Nat.eq_of_testBit_eq; intro i
    rw [sectorSyn, sectorSyn, sectorSyn, Nat.testBit_xor, hzSyndrome_testBit, hzSyndrome_testBit,
        hzSyndrome_testBit, dotGF2_xor_right]
    by_cases hi : i < 36 <;> simp [hi]
  | Z =>
    apply Nat.eq_of_testBit_eq; intro i
    rw [sectorSyn, sectorSyn, sectorSyn, Nat.testBit_xor, hxSyndrome_testBit, hxSyndrome_testBit,
        hxSyndrome_testBit, dotGF2_xor_right]
    by_cases hi : i < 36 <;> simp [hi]

private theorem sectorSyn_lt36 (sec : Sector) (x : Nat) : sectorSyn sec x < 2 ^ 36 := by
  apply lt_two_pow_of_testBit_false _ 36
  intro i hi; cases sec with
  | X => unfold sectorSyn; rw [hzSyndrome_testBit]; simp [show ¬ i < 36 by omega]
  | Z => unfold sectorSyn; rw [hxSyndrome_testBit]; simp [show ¬ i < 36 by omega]

private theorem replicate_add {α : Type _} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private def nNoisy6 : Nat := 4320
private theorem nNoisy6_eq : nNoisy6 = 4320 := rfl

/-- Sector logical observable map. -/
def sectorObs (sec : Sector) (st : Nat) : Nat :=
  match sec with | .X => lzLogical st | .Z => lxLogical st

/-- Logical observables depend only on the 72 data qubits (`bits 0..71`). -/
theorem obs_mask72 (sec : Sector) (x : Nat) :
    (match sec with | .X => lzLogical x | .Z => lxLogical x) =
    (match sec with | .X => lzLogical (x &&& ((1 <<< 72) - 1)) | .Z => lxLogical (x &&& ((1 <<< 72) - 1))) := by
  have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdot : ∀ d, dotGF2 72 d x = dotGF2 72 d (x &&& ((1 <<< 72) - 1)) := by
    intro d
    have hgo : ∀ w ≤ 72, dotGF2 w d x = dotGF2 w d (x &&& ((1 <<< 72) - 1)) := by
      intro w hw
      induction w with
      | zero => rfl
      | succ w ih =>
        simp only [dotGF2, ih (Nat.le_of_lt hw), Nat.testBit_and]
        have hbit : ((1 <<< 72) - 1).testBit w = true := by
          rw [h1shl72, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega : w < 72)
        rw [hbit, Bool.and_true]
    exact hgo 72 (Nat.le_refl 72)
  cases sec
  · unfold lzLogical
    have hrec : ∀ k acc, lzLogical.go x k acc = lzLogical.go (x &&& ((1 <<< 72) - 1)) k acc := by
      intro k; induction k with
      | zero => intro acc; rfl
      | succ k ih => intro acc; simp only [lzLogical.go, hdot, ih]
    exact hrec 12 0
  · unfold lxLogical
    have hrec : ∀ k acc, lxLogical.go x k acc = lxLogical.go (x &&& ((1 <<< 72) - 1)) k acc := by
      intro k; induction k with
      | zero => intro acc; rfl
      | succ k ih => intro acc; simp only [lxLogical.go, hdot, ih]
    exact hrec 12 0

theorem lzLogical_mask72 (x : Nat) : lzLogical x = lzLogical (x &&& ((1 <<< 72) - 1)) :=
  obs_mask72 Sector.X x

theorem lxLogical_mask72 (x : Nat) : lxLogical x = lxLogical (x &&& ((1 <<< 72) - 1)) :=
  obs_mask72 Sector.Z x

private theorem sectorObs_mask72 (sec : Sector) (x : Nat) :
    sectorObs sec x = sectorObs sec (x &&& ((1 <<< 72) - 1)) :=
  obs_mask72 sec x

private theorem packSigR108_r0 (sec : Sector) (st rec : Nat) :
    (packSigR 108 sec st rec &&& ((1 <<< 36) - 1)) = (rec &&& ((1 <<< 36) - 1)) := by
  unfold packSigR; apply Nat.eq_of_testBit_eq; intro i
  have h1shl36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 36
  · have hnot : ¬ 108 ≤ i := by omega
    have hlt108 : i < 108 := by omega
    simp [hi, hnot, hlt108]
  · simp [hi]

private theorem packSigR108_r1 (sec : Sector) (st rec : Nat) :
    ((packSigR 108 sec st rec >>> 36) &&& ((1 <<< 36) - 1)) = ((rec >>> 36) &&& ((1 <<< 36) - 1)) := by
  unfold packSigR; apply Nat.eq_of_testBit_eq; intro i
  have h1shl36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 36
  · have hnot : ¬ 108 ≤ 36 + i := by omega
    have hlt108 : 36 + i < 108 := by omega
    simp [hi, hnot, hlt108]
  · simp [hi]

private theorem packSigR108_r2 (sec : Sector) (st rec : Nat) :
    ((packSigR 108 sec st rec >>> 72) &&& ((1 <<< 36) - 1)) = ((rec >>> 72) &&& ((1 <<< 36) - 1)) := by
  unfold packSigR; apply Nat.eq_of_testBit_eq; intro i
  have h1shl36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 36
  · have hnot : ¬ 108 ≤ 72 + i := by omega
    have hlt108 : 72 + i < 108 := by omega
    simp [hi, hnot, hlt108]
  · simp [hi]

private theorem packSigR108_obs (sec : Sector) (st rec : Nat) :
    (packSigR 108 sec st rec >>> 108) = sectorObs sec st := by
  unfold packSigR sectorObs; apply Nat.eq_of_testBit_eq; intro i
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    h1shl108, Nat.testBit_two_pow_sub_one]
  have hnot108 : ¬ 108 + i < 108 := by omega
  have hle : 108 ≤ 108 + i := by omega
  have hsub : 108 + i - 108 = i := by omega
  cases sec <;> simp [hnot108, hle, hsub]

/-! ### 1. Cycle-Level Locality & Uniform Stencil Check (`R = 1`, 3 Cycles) -/

/-- Exact 1-cycle op length of `ibmCycle ibmStandardSchedule c noisy`. -/
private theorem ibmCycle_std_length (c : Nat) (noisy : Bool) :
    (ibmCycle ibmStandardSchedule c noisy).length = 720 := by
  have h0 : (ibmCycle ibmStandardSchedule 0 true).length = 720 := by decide +kernel
  have h1 : ∀ (c' : Nat) (n' : Bool),
      (ibmCycle ibmStandardSchedule c' n').length = (ibmCycle ibmStandardSchedule 0 true).length := by
    intro c' n'
    unfold ibmCycle
    simp [ibmStandardSchedule]
  rw [h1 c noisy, h0]

/-- `execFwd` with empty fault masks ignores the `noisy : Bool` flag on every op in `ibmCycle`. -/
private theorem execFwd_ibmCycle_ignore_noisy (sec : Sector) (sched : Schedule) (c : Nat)
    (n1 n2 : Bool) (st rec : Nat) :
    execFwd sec (ibmCycle sched c n1) [] st rec = execFwd sec (ibmCycle sched c n2) [] st rec := by
  have hmap : ∀ (ops : List Op) (f : Op → Op),
      (∀ op ∈ ops, ∀ s r, stepOp sec (f op) s r = stepOp sec op s r) →
      ∀ s r, execFwd sec (ops.map f) [] s r = execFwd sec ops [] s r := by
    intro ops f hf
    induction ops with
    | nil => intro _ _; rfl
    | cons op ops ih =>
      intro s r
      simp only [List.map_cons, execFwd, hf op (List.mem_cons_self ..) s r]
      exact ih (fun o ho => hf o (List.mem_cons_of_mem op ho)) _ _
  let setNoisy (b : Bool) : Op → Op
    | .cnot c t _ => .cnot c t b
    | .prepX j _ => .prepX j b
    | .prepZ j _ => .prepZ j b
    | .measX j bit _ => .measX j bit b
    | .measZ j bit _ => .measZ j bit b
    | .idle q _ => .idle q b
  have hstep_set : ∀ (b : Bool) (op : Op) (s r : Nat), stepOp sec (setNoisy b op) s r = stepOp sec op s r := by
    intro b op s r; cases op <;> cases sec <;> rfl
  have hcyc_set : ∀ (b : Bool), ibmCycle sched c b = (ibmCycle sched c false).map (setNoisy b) := by
    intro b
    have hZ0 : (match sched.sZ 0 with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) b)) =
        (match sched.sZ 0 with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false)).map (setNoisy b) := by
      cases sched.sZ 0 <;> simp [setNoisy]
    have hX6 : (match sched.sX 6 with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) b)) =
        (match sched.sX 6 with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)).map (setNoisy b) := by
      cases sched.sX 6 <;> simp [setNoisy]
    have h15 : ∀ t : Fin 7,
        ((match sched.sX t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) b)) ++
         (match sched.sZ t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) b))) =
        ((match sched.sX t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)) ++
         (match sched.sZ t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false))).map (setNoisy b) := by
      intro t; rw [List.map_append]; congr 1
      · cases sched.sX t <;> simp [setNoisy]
      · cases sched.sZ t <;> simp [setNoisy]
    have h15_eq :
        (([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).flatMap fun t =>
          (match sched.sX t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) b)) ++
          (match sched.sZ t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) b))) =
        (([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).flatMap fun t =>
          (match sched.sX t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) false)) ++
          (match sched.sZ t with | none => [] | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) false))).map (setNoisy b) := by
      rw [List.map_flatMap]; congr 1; funext t; exact h15 t
    have hcongr : ∀ {α} {a1 a2 b1 b2 : List α}, a1 = a2 → b1 = b2 → a1 ++ b1 = a2 ++ b2 :=
      fun h1 h2 => by rw [h1, h2]
    unfold ibmCycle
    simp only [List.map_append]
    repeat (apply hcongr)
    all_goals first | exact hZ0 | exact hX6 | exact h15_eq | simp [setNoisy]
  rw [hcyc_set n1, hcyc_set n2, hmap _ _ (fun op _ => hstep_set n1 op), hmap _ _ (fun op _ => hstep_set n2 op)]

/-- Generalization of `ibmCycle_shift_meas` for arbitrary `noisy : Bool` and arbitrary single fault mask list `ms`. -/
private theorem ibmCycle_shift_meas_masks (sec : Sector) (sched : Schedule) (cyc : Nat) (noisy : Bool)
    (ms : List Nat) (st : Nat) :
    (execFwd sec (ibmCycle sched cyc noisy) ms st 0).1 = (execFwd sec (ibmCycle sched 0 noisy) ms st 0).1 ∧
    (execFwd sec (ibmCycle sched cyc noisy) ms st 0).2 = ((execFwd sec (ibmCycle sched 0 noisy) ms st 0).2 <<< (36 * cyc)) := by
  let shiftOp (off : Nat) : Op → Op
    | .measX j bit n => .measX j (off + bit) n
    | .measZ j bit n => .measZ j (off + bit) n
    | o => o
  have hshl_add : ∀ a b : Nat, (1 : Nat) <<< (a + b) = ((1 : Nat) <<< b) <<< a := fun a b => by
    simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm]
  have hbefore : ∀ op, opFaultBefore (shiftOp (36 * cyc) op) = opFaultBefore op := by
    intro op; cases op <;> rfl
  have hstep_shift : ∀ op s r,
      (stepOp sec (shiftOp (36 * cyc) op) s (r <<< (36 * cyc))).1 = (stepOp sec op s r).1 ∧
      (stepOp sec (shiftOp (36 * cyc) op) s (r <<< (36 * cyc))).2 = ((stepOp sec op s r).2 <<< (36 * cyc)) := by
    intro op s r
    cases op with
    | cnot c t n => cases sec <;> simp [shiftOp, stepOp]
    | prepX j n => simp [shiftOp, stepOp]
    | prepZ j n => simp [shiftOp, stepOp]
    | idle q n => simp [shiftOp, stepOp]
    | measX j bit n =>
      cases sec with
      | X => simp [shiftOp, stepOp]
      | Z =>
        simp only [shiftOp, stepOp]
        cases s.testBit (xAncWire j)
        · simp
        · simp only [↓reduceIte, Nat.shiftLeft_xor_distrib, hshl_add, and_self]
    | measZ j bit n =>
      cases sec with
      | X =>
        simp only [shiftOp, stepOp]
        cases s.testBit (zAncWire j)
        · simp
        · simp only [↓reduceIte, Nat.shiftLeft_xor_distrib, hshl_add, and_self]
      | Z => simp [shiftOp, stepOp]
  have hshift_list : ∀ (ops : List Op) (ms' : List Nat) (st rec : Nat),
      (execFwd sec (ops.map (shiftOp (36 * cyc))) ms' st (rec <<< (36 * cyc))).1 =
        (execFwd sec ops ms' st rec).1 ∧
      (execFwd sec (ops.map (shiftOp (36 * cyc))) ms' st (rec <<< (36 * cyc))).2 =
        ((execFwd sec ops ms' st rec).2 <<< (36 * cyc)) := by
    intro ops
    induction ops with
    | nil => intro _ _ _; exact ⟨rfl, rfl⟩
    | cons op ops ih =>
      intro ms' st rec
      cases ms' with
      | nil =>
        simp only [List.map_cons, execFwd]
        have hs := hstep_shift op st rec
        rw [hs.1, hs.2]; exact ih [] _ _
      | cons m ms' =>
        simp only [List.map_cons, execFwd, stepWithMask, hbefore]
        cases opFaultBefore op
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hs := hstep_shift op st rec
          rw [hs.1, hs.2]; exact ih ms' _ _
        · simp only [↓reduceIte]
          have hs := hstep_shift op (st ^^^ m) rec
          rw [hs.1, hs.2]; exact ih ms' _ _
  have hmap : ibmCycle sched cyc noisy = (ibmCycle sched 0 noisy).map (shiftOp (36 * cyc)) := by
    have hZ0 : (match sched.sZ 0 with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)) =
      List.map (shiftOp (36 * cyc)) (match sched.sZ 0 with
      | none => []
      | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)) := by
      cases sched.sZ 0 <;> simp [shiftOp]
    have hX6 : (match sched.sX 6 with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) =
      List.map (shiftOp (36 * cyc)) (match sched.sX 6 with
      | none => []
      | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) := by
      cases sched.sX 6 <;> simp [shiftOp]
    have h15 : ∀ t : Fin 7,
      ((match sched.sX t with
        | none => []
        | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
       (match sched.sZ t with
        | none => []
        | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36))) =
      List.map (shiftOp (36 * cyc))
      ((match sched.sX t with
        | none => []
        | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
       (match sched.sZ t with
        | none => []
        | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36))) := by
      intro t; rw [List.map_append]; congr 1
      · cases sched.sX t <;> simp [shiftOp]
      · cases sched.sZ t <;> simp [shiftOp]
    have h15_eq : List.flatMap (fun t =>
      (match sched.sX t with
        | none => []
        | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
       (match sched.sZ t with
        | none => []
        | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)))
      ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)) =
      List.map (shiftOp (36 * cyc)) (List.flatMap (fun t =>
      (match sched.sX t with
        | none => []
        | some d => List.map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy) (List.range 36)) ++
       (match sched.sZ t with
        | none => []
        | some d => List.map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy) (List.range 36)))
      ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7))) := by
      rw [List.map_flatMap]; congr 1; funext t; exact h15 t
    have hcongr : ∀ {α} {a1 a2 b1 b2 : List α}, a1 = a2 → b1 = b2 → a1 ++ b1 = a2 ++ b2 :=
      fun h1 h2 => by rw [h1, h2]
    unfold ibmCycle
    simp only [List.map_append]
    repeat (apply hcongr)
    all_goals first | exact hZ0 | exact hX6 | exact h15_eq | simp [shiftOp]
  rw [hmap]
  simpa using hshift_list (ibmCycle sched 0 noisy) ms st 0

/-- 1-cycle local stencil check on `R = 1` (`ibmBB72CircuitR 1 ibmStandardSchedule`, 108 raw meas bits):
    Verifies via single backward sweep over cycle 0 that EVERY single physical fault alternative `(k, f)`
    in cycle 0 has:
    1. 2-cycle sparsified detector locality (`d0 = 0 ∨ d2 = 0`, where `d0 = r0`, `d1 = r1 ^^^ r0`, `d2 = r2 ^^^ r1`),
    2. `r2` equals the exact check syndrome of the final data error (guaranteed since `ibmCycle 2 false` is noiseless),
    3. `coarse = (obs <<< 36) ^^^ r2` is either `0` or present in `keys`/`keyTrie`! -/
def checkStencilSig (keys : Vec180 Nat) (kt : KeyTrie) (s : Nat) : Bool :=
  let r0 := s &&& ((1 <<< 36) - 1)
  let r1 := (s >>> 36) &&& ((1 <<< 36) - 1)
  let r2 := (s >>> 72) &&& ((1 <<< 36) - 1)
  let obs := s >>> 108
  let d0 := r0
  let d2 := r2 ^^^ r1
  let coarse := (obs <<< 36) ^^^ r2
  let localOk := (d0 == 0) || (d2 == 0)
  let keyOk := if coarse == 0 then true
    else match kt.lookup coarse with
      | some idx => idx < 180 && (keys.get idx == coarse)
      | none => false
  localOk && keyOk

def checkOpStencil (sec : Sector) (keys : Vec180 Nat) (kt : KeyTrie) (S : Vec144 Nat) (op : Op) : Bool :=
  match op with
  | .cnot ctrl tgt true =>
    let sc := S.get ctrl
    let st := S.get tgt
    checkStencilSig keys kt sc && checkStencilSig keys kt st && checkStencilSig keys kt (sc ^^^ st)
  | .idle q true => checkStencilSig keys kt (S.get q)
  | .prepX j true => match sec with | .Z => checkStencilSig keys kt (S.get (xAncWire j)) | .X => true
  | .measX j _ true => match sec with | .Z => checkStencilSig keys kt (S.get (xAncWire j)) | .X => true
  | .prepZ j true => match sec with | .X => checkStencilSig keys kt (S.get (zAncWire j)) | .Z => true
  | .measZ j _ true => match sec with | .X => checkStencilSig keys kt (S.get (zAncWire j)) | .Z => true
  | _ => true

def bwdCheckStencilRev (sec : Sector) (keys : Vec180 Nat) (kt : KeyTrie) : List Op → Vec144 Nat → Bool
  | [], _ => true
  | op :: revOps, S =>
    if opFaultBefore op then
      let S' := stepBwd sec op S
      checkOpStencil sec keys kt S' op && bwdCheckStencilRev sec keys kt revOps S'
    else
      checkOpStencil sec keys kt S op && bwdCheckStencilRev sec keys kt revOps (stepBwd sec op S)

def checkOneCycleStencil (sec : Sector) (keys : Vec180 Nat) (kt : KeyTrie) : Bool :=
  bwdCheckStencilRev sec keys kt (ibmBB72CircuitR 1 ibmStandardSchedule).reverse (initSensR 108 sec)

theorem stencil_X_ok : checkOneCycleStencil Sector.X SectorX.keys SectorX.keyTrie = true := by
  decide +kernel

theorem stencil_Z_ok : checkOneCycleStencil Sector.Z SectorZ.keys SectorZ.keyTrie = true := by
  decide +kernel

theorem tailBasis_X_ok : checkTailCycleBasis Sector.X ibmStandardSchedule = true := by
  decide +kernel

theorem tailBasis_Z_ok : checkTailCycleBasis Sector.Z ibmStandardSchedule = true := by
  decide +kernel

/-! ### 2. Pure Combinatorial All-Rounds Reduction Lemma -/

/-- XOR-fold all 36-bit cycle chunks of an arbitrary detector bitmask `det` (for cycles `< N`). -/
def foldSyn36 (N : Nat) (det : Nat) : Nat :=
  (List.range N).foldl (fun acc c => acc ^^^ ((det >>> (36 * c)) &&& ((1 <<< 36) - 1))) 0

private theorem foldSyn36_zero (N : Nat) : foldSyn36 N 0 = 0 := by
  unfold foldSyn36
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    simp

private theorem foldSyn36_xor (N a b : Nat) : foldSyn36 N (a ^^^ b) = foldSyn36 N a ^^^ foldSyn36 N b := by
  unfold foldSyn36
  have hgo : ∀ k x1 x2,
      (List.range k).foldl (fun acc c => acc ^^^ (((a ^^^ b) >>> (36 * c)) &&& ((1 <<< 36) - 1))) (x1 ^^^ x2) =
      (List.range k).foldl (fun acc c => acc ^^^ ((a >>> (36 * c)) &&& ((1 <<< 36) - 1))) x1 ^^^
      (List.range k).foldl (fun acc c => acc ^^^ ((b >>> (36 * c)) &&& ((1 <<< 36) - 1))) x2 := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro x1 x2
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih x1 x2]
      have hchunk : (((a ^^^ b) >>> (36 * k)) &&& ((1 <<< 36) - 1)) =
          ((a >>> (36 * k)) &&& ((1 <<< 36) - 1)) ^^^ ((b >>> (36 * k)) &&& ((1 <<< 36) - 1)) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor]
        cases ((1 <<< 36) - 1).testBit i <;> simp
      rw [hchunk]
      simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  simpa using hgo N 0 0

private theorem foldSyn36_xorList (N : Nat) (xs : List Nat) :
    foldSyn36 N (xorList xs) = xorList (xs.map (foldSyn36 N)) := by
  induction xs with
  | nil => exact foldSyn36_zero N
  | cons x xs ih =>
    simp only [xorList_cons, List.map_cons, foldSyn36_xor, ih]

/-- A single-fault 2-cycle stencil record `(cyc, opIdx, fault, detLocal, obsLocal, r2Local, startCyc)`. -/
structure LocalFault where
  cyc : Nat
  opIdx : Nat
  fault : PhysFault
  detLocal : Nat      -- 108-bit sparsified detector stencil (bits 0..107)
  obsLocal : Nat      -- 12-bit logical observable parity
  r2Local : Nat       -- 36-bit asymptotic check syndrome (= d0 ^^^ d1 ^^^ d2)
  startCyc : Nat      -- cyc (if d2 = 0) or cyc + 1 (if d0 = 0)

/-- Every `LocalFault` has detector support strictly inside `[36 * startCyc, 36 * (startCyc + 2))`. -/
def LocalFault.wf (keys : Vec180 Nat) (a : LocalFault) : Prop :=
  a.cyc ≤ a.startCyc ∧ a.startCyc ≤ a.cyc + 1 ∧
  a.r2Local < 2 ^ 36 ∧ a.obsLocal < 2 ^ 12 ∧
  (∀ i, i < 36 * a.startCyc → (a.detLocal <<< (36 * a.cyc)).testBit i = false) ∧
  (∀ i, 36 * (a.startCyc + 2) ≤ i → (a.detLocal <<< (36 * a.cyc)).testBit i = false) ∧
  (∀ N, a.cyc + 3 ≤ N → foldSyn36 N (a.detLocal <<< (36 * a.cyc)) = a.r2Local) ∧
  (((a.obsLocal <<< 36) ^^^ a.r2Local = 0) ∨ ∃ idx < 180, keys.get idx = ((a.obsLocal <<< 36) ^^^ a.r2Local))

private theorem xorList_perm_eq {xs ys : List Nat} (hp : xs.Perm ys) : xorList xs = xorList ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [xorList_cons, ih]
  | swap x y l => simp only [xorList_cons, nat_xor_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem le4_silent_obs_zero (keys : Vec180 Nat) (pt : PairTrie)
    (hpt : checkPairTrie keys pt = true) (N : Nat)
    (fs : List LocalFault) (hlen : fs.length ≤ 4)
    (hwf : ∀ a ∈ fs, a.wf keys ∧ a.cyc + 3 ≤ N)
    (hdet0 : xorList (fs.map fun a => a.detLocal <<< (36 * a.cyc)) = 0) :
    xorList (fs.map LocalFault.obsLocal) = 0 := by
  have hfold := congrArg (foldSyn36 N) hdet0
  rw [foldSyn36_zero, foldSyn36_xorList, List.map_map] at hfold
  have hmap_r2 : (fs.map (foldSyn36 N ∘ fun a => a.detLocal <<< (36 * a.cyc))) = fs.map LocalFault.r2Local := by
    apply List.map_congr_left
    intro a ha; exact (hwf a ha).1.2.2.2.2.2.2.1 N (hwf a ha).2
  rw [hmap_r2] at hfold
  let coarseOf (a : LocalFault) : Nat := (a.obsLocal <<< 36) ^^^ a.r2Local
  have hsyn_c : ∀ a : LocalFault, a.r2Local < 2 ^ 36 → synPart (coarseOf a) = a.r2Local := by
    intro a hr2
    have h1shl36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [synPart, coarseOf, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft,
      h1shl36, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 36
    · have hlt : ¬ 36 ≤ i := by omega
      simp [hi, hlt]
    · have h0 : a.r2Local.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr2 (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, h0]
  have hobs_c : ∀ a : LocalFault, a.r2Local < 2 ^ 36 → obsPart (coarseOf a) = a.obsLocal := by
    intro a hr2
    apply Nat.eq_of_testBit_eq; intro i
    simp only [obsPart, coarseOf, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have hr0 : a.r2Local.testBit (36 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr2 (Nat.pow_le_pow_right (by omega) (by omega)))
    have hle : 36 ≤ 36 + i := by omega
    have hsub : 36 + i - 36 = i := by omega
    simp [hr0, hle, hsub]
  let nz := fs.filter (fun a => coarseOf a != 0)
  have hnz_len : nz.length ≤ 4 := Nat.le_trans (List.length_filter_le _ _) hlen
  have hnz_xor : xorList (nz.map coarseOf) = xorList (fs.map coarseOf) := by
    have hgo : ∀ xs : List LocalFault, xorList ((xs.filter (fun a => coarseOf a != 0)).map coarseOf) = xorList (xs.map coarseOf) := by
      intro xs; induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.filter_cons]
        cases hc : (coarseOf a != 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, xorList_cons, ih]
          have hc0 : coarseOf a = 0 := by simpa [bne_iff_ne] using hc
          rw [hc0, Nat.zero_xor]
        · simp only [↓reduceIte, List.map_cons, xorList_cons, ih]
    exact hgo fs
  have hextract : ∀ xs : List LocalFault, (∀ a ∈ xs, ∃ idx < 180, keys.get idx = coarseOf a) →
      ∃ idxs : List Nat, idxs.length = xs.length ∧ (∀ i ∈ idxs, i < 180) ∧
        xorList (idxs.map keys.get) = xorList (xs.map coarseOf) := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, (fun _ h => nomatch h), rfl⟩
    | cons a xs ih =>
      intro hmem
      obtain ⟨idx, hidx, hkey⟩ := hmem a (List.mem_cons_self ..)
      obtain ⟨idxs, hl, hb, hx⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem a hx))
      refine ⟨idx :: idxs, by simp [hl], ?_, ?_⟩
      · intro i hi; simp only [List.mem_cons] at hi; rcases hi with rfl | hi; exact hidx; exact hb i hi
      · simp only [List.map_cons, xorList_cons, hkey, hx]
  have hnz_mem : ∀ a ∈ nz, ∃ idx < 180, keys.get idx = coarseOf a := by
    intro a ha
    have ⟨ha_fs, ha_nz⟩ := List.mem_filter.mp ha
    rcases (hwf a ha_fs).1.2.2.2.2.2.2.2 with hc0 | hex
    · simp [coarseOf, hc0] at ha_nz
    · exact hex
  obtain ⟨idxs, hid_len, hid_bnd, hid_xor⟩ := hextract nz hnz_mem
  have hsyn_map : ∀ xs : List LocalFault, (∀ a ∈ xs, a.r2Local < 2 ^ 36) →
      synPart (xorList (xs.map coarseOf)) = xorList (xs.map LocalFault.r2Local) ∧
      obsPart (xorList (xs.map coarseOf)) = xorList (xs.map LocalFault.obsLocal) := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨synPart_zero, obsPart_zero⟩
    | cons a xs ih =>
      intro hr
      have ha := hr a (List.mem_cons_self ..)
      have hxs := ih (fun x hx => hr x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, xorList_cons, synPart_xor, obsPart_xor, hsyn_c a ha, hobs_c a ha, hxs.1, hxs.2, and_self]
  have hfs_r2 := hsyn_map fs (fun a ha => (hwf a ha).1.2.2.1)
  have hsyn0 : synPart (xorList (idxs.map keys.get)) = 0 := by
    rw [hid_xor, hnz_xor, hfs_r2.1, hfold]
  have hobs0 := checkPairTrie_no_bad_le4 keys pt hpt idxs (hid_len ▸ hnz_len) hid_bnd hsyn0
  rw [hid_xor, hnz_xor, hfs_r2.2] at hobs0
  exact hobs0

/-- Insertion sort on `List LocalFault` by `startCyc` (pure structural recursion, returns a permutation). -/
private def insertByStart (a : LocalFault) : List LocalFault → List LocalFault
  | [] => [a]
  | b :: bs => if a.startCyc ≤ b.startCyc then a :: b :: bs else b :: insertByStart a bs

private def sortByStart : List LocalFault → List LocalFault
  | [] => []
  | a :: as => insertByStart a (sortByStart as)

private theorem insertByStart_perm (a : LocalFault) (xs : List LocalFault) :
    (insertByStart a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold insertByStart
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b bs)

private theorem sortByStart_perm (xs : List LocalFault) : (sortByStart xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a as ih =>
    exact (insertByStart_perm a (sortByStart as)).trans (List.Perm.cons a ih)

private def isSortedStart : List LocalFault → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.startCyc ≤ b.startCyc ∧ isSortedStart (b :: rest)

private theorem insertByStart_sorted (a : LocalFault) (xs : List LocalFault) (hs : isSortedStart xs) :
    isSortedStart (insertByStart a xs) := by
  induction xs with
  | nil => trivial
  | cons b bs ih =>
    unfold insertByStart
    split
    · rename_i hle; exact ⟨hle, hs⟩
    · rename_i hgt
      cases bs with
      | nil => exact ⟨by omega, trivial⟩
      | cons c cs =>
        rcases hs with ⟨hbc, hccs⟩
        have ih' := ih hccs
        unfold insertByStart at ih' ⊢
        by_cases hca : a.startCyc ≤ c.startCyc <;> simp only [hca, ↓reduceIte] at ih' ⊢
        · exact ⟨by omega, ih'⟩
        · exact ⟨hbc, ih'⟩

private theorem sortByStart_sorted (xs : List LocalFault) : isSortedStart (sortByStart xs) := by
  induction xs with
  | nil => trivial
  | cons a as ih => exact insertByStart_sorted a (sortByStart as) ih

/-- Disjointness lemma: if `A` has all detector bits `< cut` and `B` has all detector bits `≥ cut`,
    then `A ^^^ B = 0 → A = 0 ∧ B = 0`. -/
private theorem disjoint_xor_eq_zero (cut a b : Nat)
    (ha : ∀ i, cut ≤ i → a.testBit i = false)
    (hb : ∀ i, i < cut → b.testBit i = false)
    (h : a ^^^ b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
    by_cases hi : i < cut
    · have h0 := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_xor, hb i hi, Bool.xor_false, Nat.zero_testBit] at h0; exact h0
    · exact ha i (by omega)
  · apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
    by_cases hi : i < cut
    · exact hb i hi
    · have h0 := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_xor, ha i (by omega), Bool.false_xor, Nat.zero_testBit] at h0; exact h0

private theorem xorList_testBit_false (xs : List Nat) (i : Nat)
    (h : ∀ x ∈ xs, x.testBit i = false) : (xorList xs).testBit i = false := by
  induction xs with
  | nil => exact Nat.zero_testBit i
  | cons x xs ih =>
    rw [xorList_cons, Nat.testBit_xor, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]; rfl

/-- **Pure Combinatorial All-Rounds Persistence Engine:**
    Given ANY list `fs : List LocalFault` of length `≤ 5` with `xorList det = 0`, EITHER
    `xorList obs = 0` directly via `checkPairTrie_no_bad_le4` (weight `≤ 4` or split across a gap `≥ 2`),
    OR all faults fit inside a shifted 6-cycle window `[cMin .. cMin + 5]` (`∀ a ∈ fs, cMin ≤ a.cyc ∧ a.cyc - cMin < 6`)! -/
theorem allRounds_cluster_or_zero (keys : Vec180 Nat) (pt : PairTrie)
    (hpt : checkPairTrie keys pt = true) (N : Nat)
    (fs : List LocalFault) (hlen : fs.length ≤ 5)
    (hwf : ∀ a ∈ fs, a.wf keys ∧ a.cyc + 3 ≤ N)
    (hdet0 : xorList (fs.map fun a => a.detLocal <<< (36 * a.cyc)) = 0) :
    xorList (fs.map LocalFault.obsLocal) = 0 ∨
    ∃ cMin : Nat, ∀ a ∈ fs, cMin ≤ a.cyc ∧ a.cyc - cMin < 6 := by
  by_cases h4 : fs.length ≤ 4
  · exact Or.inl (le4_silent_obs_zero keys pt hpt N fs h4 hwf hdet0)
  · have h5 : fs.length = 5 := by omega
    let ss := sortByStart fs
    have hperm : ss.Perm fs := sortByStart_perm fs
    have hss_len : ss.length = 5 := hperm.length_eq.trans h5
    have hss_sorted : isSortedStart ss := sortByStart_sorted fs
    have hss_wf : ∀ a ∈ ss, a.wf keys ∧ a.cyc + 3 ≤ N := fun a ha => hwf a (hperm.subset ha)
    have hss_det0 : xorList (ss.map fun a => a.detLocal <<< (36 * a.cyc)) = 0 := by
      rw [xorList_perm_eq (hperm.map _)]; exact hdet0
    have hss_obs : xorList (ss.map LocalFault.obsLocal) = xorList (fs.map LocalFault.obsLocal) :=
      xorList_perm_eq (hperm.map _)
    match hss_eq : ss with
    | [a1, a2, a3, a4, a5] =>
      rw [hss_eq] at hss_sorted hss_wf hss_det0 hss_obs
      rcases hss_sorted with ⟨h12, h23, h34, h45, _⟩
      have hsplit : ∀ (pref suff : List LocalFault) (cut : Nat),
          pref ++ suff = [a1, a2, a3, a4, a5] →
          pref.length ≤ 4 → suff.length ≤ 4 →
          (∀ a ∈ pref, a.startCyc + 2 ≤ cut) →
          (∀ b ∈ suff, cut ≤ b.startCyc) →
          xorList ([a1, a2, a3, a4, a5].map LocalFault.obsLocal) = 0 := by
        intro pref suff cut hcat hpl hsl hhi hlo
        have hpwf : ∀ a ∈ pref, a.wf keys ∧ a.cyc + 3 ≤ N := fun a ha => hss_wf a (hcat ▸ List.mem_append_left suff ha)
        have hswf : ∀ b ∈ suff, b.wf keys ∧ b.cyc + 3 ≤ N := fun b hb => hss_wf b (hcat ▸ List.mem_append_right pref hb)
        have hcat_det : xorList (pref.map fun a => a.detLocal <<< (36 * a.cyc)) ^^^
                        xorList (suff.map fun a => a.detLocal <<< (36 * a.cyc)) = 0 := by
          have hxl_app : ∀ xs ys : List Nat, xorList (xs ++ ys) = xorList xs ^^^ xorList ys := by
            intro xs ys; induction xs with
            | nil => simp [xorList]
            | cons x xs ih => simp [xorList_cons, ih, Nat.xor_assoc]
          rw [← hxl_app, ← List.map_append, hcat]; exact hss_det0
        have ⟨hp0, hs0⟩ := disjoint_xor_eq_zero (36 * cut) _ _
          (fun i hi => xorList_testBit_false _ i (by
            intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
            exact (hpwf a ha).1.2.2.2.2.2.1 i (Nat.le_trans (Nat.mul_le_mul_left 36 (hhi a ha)) hi)))
          (fun i hi => xorList_testBit_false _ i (by
            intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨b, hb, rfl⟩
            exact (hswf b hb).1.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 36 (hlo b hb)))))
          hcat_det
        have hop := le4_silent_obs_zero keys pt hpt N pref hpl hpwf hp0
        have hos := le4_silent_obs_zero keys pt hpt N suff hsl hswf hs0
        have hxl_app : ∀ xs ys : List Nat, xorList (xs ++ ys) = xorList xs ^^^ xorList ys := by
          intro xs ys; induction xs with
          | nil => simp [xorList]
          | cons x xs ih => simp [xorList_cons, ih, Nat.xor_assoc]
        rw [← hcat, List.map_append, hxl_app, hop, hos]; rfl
      by_cases g1 : a1.startCyc + 2 ≤ a2.startCyc
      · left; rw [← hss_obs]
        exact hsplit [a1] [a2, a3, a4, a5] (a1.startCyc + 2) rfl (by simp) (by simp)
          (by intro a ha; simp at ha; subst ha; omega)
          (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> omega)
      · by_cases g2 : a2.startCyc + 2 ≤ a3.startCyc
        · left; rw [← hss_obs]
          exact hsplit [a1, a2] [a3, a4, a5] (a2.startCyc + 2) rfl (by simp) (by simp)
            (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> omega)
            (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl <;> omega)
        · by_cases g3 : a3.startCyc + 2 ≤ a4.startCyc
          · left; rw [← hss_obs]
            exact hsplit [a1, a2, a3] [a4, a5] (a3.startCyc + 2) rfl (by simp) (by simp)
              (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> omega)
              (by intro b hb; simp at hb; rcases hb with rfl | rfl <;> omega)
          · by_cases g4 : a4.startCyc + 2 ≤ a5.startCyc
            · left; rw [← hss_obs]
              exact hsplit [a1, a2, a3, a4] [a5] (a4.startCyc + 2) rfl (by simp) (by simp)
                (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> omega)
                (by intro b hb; simp at hb; subst hb; omega)
            · right
              let cMin := min a1.cyc (min a2.cyc (min a3.cyc (min a4.cyc a5.cyc)))
              refine ⟨cMin, fun a ha => ?_⟩
              have ha_ss : a ∈ [a1, a2, a3, a4, a5] := hss_eq ▸ hperm.symm.subset ha
              have hw1 := (hss_wf a1 (by simp)).1
              have hw2 := (hss_wf a2 (by simp)).1
              have hw3 := (hss_wf a3 (by simp)).1
              have hw4 := (hss_wf a4 (by simp)).1
              have hw5 := (hss_wf a5 (by simp)).1
              have hs5_le : a5.startCyc ≤ a1.startCyc + 4 := by omega
              have hs1_le : a1.startCyc ≤ cMin + 1 := by
                dsimp only [cMin]
                have h1 := hw1.2.1; have h2 := hw2.2.1; have h3 := hw3.2.1; have h4 := hw4.2.1; have h5 := hw5.2.1
                omega
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_ss
              rcases ha_ss with rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only [cMin]; have := hw1.1; have := hw2.1; have := hw3.1; have := hw4.1; have := hw5.1; omega)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hss_eq] at hss_len

/-! ### 3. Exact Single-Fault Decomposition & All-Rounds Persistence Theorems -/

private def singleMaskAt (idx m : Nat) : List Nat :=
  List.replicate idx 0 ++ [m]

private theorem execFwd_zero_masks (sec : Sector) (ops : List Op) (ms : List Nat)
    (h0 : ∀ m ∈ ms, m = 0) (st rec : Nat) :
    execFwd sec ops ms st rec = execFwd sec ops [] st rec := by
  induction ops generalizing ms st rec with
  | nil => rfl
  | cons op ops ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      have hm : m = 0 := h0 m (List.mem_cons_self ..)
      have hms : ∀ x ∈ ms, x = 0 := fun x hx => h0 x (List.mem_cons_of_mem m hx)
      subst hm
      simp only [execFwd, stepWithMask]
      have hs : (if opFaultBefore op = true then stepOp sec op (st ^^^ 0) rec
                 else ((stepOp sec op st rec).1 ^^^ 0, (stepOp sec op st rec).2)) = stepOp sec op st rec := by
        cases opFaultBefore op <;> simp
      rw [hs]; exact ih ms hms _ _

private theorem execFwd_append_ar (sec : Sector) (xs ys : List Op) (ms : List Nat) (st rec : Nat) :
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

private theorem execFwd_noiseless_rec_shift_ar (sec : Sector) (ops : List Op) (st rec : Nat) :
    execFwd sec ops [] st rec =
    ((execFwd sec ops [] st 0).1, rec ^^^ (execFwd sec ops [] st 0).2) := by
  have hrec : ∀ r, execFwd sec ops [] 0 r = (0, r) := by
    induction ops with
    | nil => intro _; rfl
    | cons op ops ih =>
      intro r; simp only [execFwd]
      have h0 : stepOp sec op 0 r = (0, r) := by cases op <;> cases sec <;> simp [stepOp, Nat.zero_testBit]
      rw [h0]; exact ih r
  have h := execFwd_xor sec ops [] [] st 0 0 rec
  simp only [xorMasks, Nat.xor_zero, Nat.zero_xor, hrec rec] at h
  simpa [Nat.xor_comm] using h

private theorem execFwd_single_decomp (sec : Sector) (ops : List Op) (ms : List Nat) :
    ∃ entries : List (Nat × Nat),
      entries.length ≤ (ms.filter (fun m => m != 0)).length ∧
      (∀ e ∈ entries, e.1 < ops.length ∧ e.2 ≠ 0 ∧ ms.getD e.1 0 = e.2) ∧
      entries.Pairwise (fun a b => a.1 < b.1) ∧
      (execFwd sec ops ms 0 0).1 = xorList (entries.map fun e => (execFwd sec ops (singleMaskAt e.1 e.2) 0 0).1) ∧
      (execFwd sec ops ms 0 0).2 = xorList (entries.map fun e => (execFwd sec ops (singleMaskAt e.1 e.2) 0 0).2) := by
  induction ops generalizing ms with
  | nil =>
    refine ⟨[], Nat.zero_le _, (fun _ h => nomatch h), List.Pairwise.nil, rfl, rfl⟩
  | cons op ops ih =>
    cases ms with
    | nil =>
      refine ⟨[], Nat.zero_le _, (fun _ h => nomatch h), List.Pairwise.nil, ?_, ?_⟩
      · exact congrArg Prod.fst (execFwd_zero sec (op :: ops))
      · exact congrArg Prod.snd (execFwd_zero sec (op :: ops))
    | cons m ms =>
      obtain ⟨es, hlen, hmem, hpw, hx1, hx2⟩ := ih ms
      have hshift_single : ∀ k v,
          execFwd sec (op :: ops) (singleMaskAt (k + 1) v) 0 0 = execFwd sec ops (singleMaskAt k v) 0 0 := by
        intro k v
        simp only [singleMaskAt, List.replicate_succ, List.cons_append, execFwd, stepWithMask]
        have h0 : (if opFaultBefore op = true then stepOp sec op (0 ^^^ 0) 0
                   else ((stepOp sec op 0 0).1 ^^^ 0, (stepOp sec op 0 0).2)) = (0, 0) := by
          cases op <;> cases sec <;> simp [opFaultBefore, stepOp, Nat.zero_testBit]
        rw [h0]
      have hstep0 : execFwd sec (op :: ops) (0 :: ms) 0 0 = execFwd sec ops ms 0 0 := by
        simp only [execFwd, stepWithMask]
        have h0 : (if opFaultBefore op = true then stepOp sec op (0 ^^^ 0) 0
                   else ((stepOp sec op 0 0).1 ^^^ 0, (stepOp sec op 0 0).2)) = (0, 0) := by
          cases op <;> cases sec <;> simp [opFaultBefore, stepOp, Nat.zero_testBit]
        rw [h0]
      let shifted := es.map (fun e => (e.1 + 1, e.2))
      have hsh1 : xorList (shifted.map fun e => (execFwd sec (op :: ops) (singleMaskAt e.1 e.2) 0 0).1) =
          (execFwd sec ops ms 0 0).1 := by
        rw [hx1]; dsimp only [shifted]; rw [List.map_map]; congr 1
        apply List.map_congr_left; intro e _; exact congrArg Prod.fst (hshift_single e.1 e.2)
      have hsh2 : xorList (shifted.map fun e => (execFwd sec (op :: ops) (singleMaskAt e.1 e.2) 0 0).2) =
          (execFwd sec ops ms 0 0).2 := by
        rw [hx2]; dsimp only [shifted]; rw [List.map_map]; congr 1
        apply List.map_congr_left; intro e _; exact congrArg Prod.snd (hshift_single e.1 e.2)
      have hsh_pw : shifted.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [shifted]
        rw [List.pairwise_map]
        exact hpw.imp (fun h => Nat.succ_lt_succ h)
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨shifted, ?_, ?_, hsh_pw, ?_, ?_⟩
        · simp [shifted, hlen]
        · intro e he; simp only [shifted, List.mem_map] at he; rcases he with ⟨e', he', rfl⟩
          obtain ⟨hlt, hne, hget⟩ := hmem e' he'
          exact ⟨Nat.succ_lt_succ hlt, hne, by simpa [List.getD] using hget⟩
        · rw [hstep0, hsh1]
        · rw [hstep0, hsh2]
      · have hxm : xorMasks [m] (0 :: ms) = m :: ms := by simp [xorMasks]
        have hsplit := execFwd_xor sec (op :: ops) [m] (0 :: ms) 0 0 0 0
        rw [hxm, Nat.xor_zero, hstep0] at hsplit
        refine ⟨(0, m) :: shifted, ?_, ?_, ?_, ?_, ?_⟩
        · have hmb : (m != 0) = true := bne_iff_ne.mpr hm0
          simp only [List.length_cons, List.filter_cons, hmb, ↓reduceIte, shifted, List.length_map]
          exact Nat.succ_le_succ hlen
        · intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨Nat.zero_lt_succ _, hm0, rfl⟩
          · simp only [shifted, List.mem_map] at he; rcases he with ⟨e', he', rfl⟩
            obtain ⟨hlt, hne, hget⟩ := hmem e' he'
            exact ⟨Nat.succ_lt_succ hlt, hne, by simpa [List.getD] using hget⟩
        · refine List.Pairwise.cons ?_ hsh_pw
          intro b hb; simp only [shifted, List.mem_map] at hb; rcases hb with ⟨e', _, rfl⟩
          exact Nat.zero_lt_succ _
        · rw [List.map_cons, xorList_cons, hsh1]
          simp only [singleMaskAt, List.replicate_zero, List.nil_append]
          simpa using congrArg Prod.fst hsplit
        · rw [List.map_cons, xorList_cons, hsh2]
          simp only [singleMaskAt, List.replicate_zero, List.nil_append]
          simpa using congrArg Prod.snd hsplit

private theorem ibmCycle_std_wf (c : Nat) (noisy : Bool) (nDet : Nat) (hdet : 36 * (c + 1) ≤ nDet) :
    ∀ op ∈ ibmCycle ibmStandardSchedule c noisy, op.wfR nDet := by
  have h0 : (ibmCycle ibmStandardSchedule 0 true).all (checkOpWfR 36) = true := by decide +kernel
  have h0f : (ibmCycle ibmStandardSchedule 0 false).all (checkOpWfR 36) = true := by decide +kernel
  have hmap := ibmCycle_shift_map ibmStandardSchedule c noisy
  intro op hop
  rw [hmap, List.mem_map] at hop
  rcases hop with ⟨op0, hop0, rfl⟩
  have hwf0 : op0.wfR 36 := by
    cases noisy
    · exact checkOpWfR_sound 36 op0 (List.all_eq_true.mp h0f op0 hop0)
    · exact checkOpWfR_sound 36 op0 (List.all_eq_true.mp h0 op0 hop0)
  cases op0 with
  | cnot _ _ _ | prepX _ _ | prepZ _ _ | idle _ _ => exact hwf0
  | measX j bit n => simp only [shiftOpMeas, Op.wfR] at hwf0 ⊢; omega
  | measZ j bit n => simp only [shiftOpMeas, Op.wfR] at hwf0 ⊢; omega

theorem ibmBB72CircuitR_std_wf (R : Nat) :
    ∀ op ∈ ibmBB72CircuitR R ibmStandardSchedule, op.wfR (36 * (R + 2)) := by
  intro op hop
  unfold ibmBB72CircuitR at hop
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with (⟨c, hc, hmem⟩ | hR) | hR1
  · exact ibmCycle_std_wf c true (36 * (R + 2)) (by omega) op hmem
  · exact ibmCycle_std_wf R false (36 * (R + 2)) (by omega) op hR
  · exact ibmCycle_std_wf (R + 1) false (36 * (R + 2)) (by omega) op hR1

theorem ibmBB72CircuitR_std_pre_wf (R : Nat) :
    ∀ op ∈ ((List.range R).flatMap (fun c => ibmCycle ibmStandardSchedule c true) ++ ibmCycle ibmStandardSchedule R false),
      op.wfR (36 * (R + 1)) := by
  intro op hop
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨c, hc, hmem⟩ | hR
  · exact ibmCycle_std_wf c true (36 * (R + 1)) (by omega) op hmem
  · exact ibmCycle_std_wf R false (36 * (R + 1)) (by omega) op hR

private theorem sparsifyDetR_xor (nDet a b : Nat) :
    sparsifyDetR nDet (a ^^^ b) = sparsifyDetR nDet a ^^^ sparsifyDetR nDet b := by
  unfold sparsifyDetR
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
  cases ((1 <<< nDet) - 1).testBit i <;> cases decide (36 ≤ i) <;>
    cases a.testBit i <;> cases b.testBit i <;>
    cases a.testBit (i - 36) <;> cases b.testBit (i - 36) <;> rfl

private theorem sparsifyDetR_xorList (nDet : Nat) (xs : List Nat) :
    sparsifyDetR nDet (xorList xs) = xorList (xs.map (sparsifyDetR nDet)) := by
  induction xs with
  | nil => unfold sparsifyDetR; simp [xorList]
  | cons x xs ih => simp only [xorList_cons, List.map_cons, sparsifyDetR_xor, ih]

private theorem obsFn_xor (sec : Sector) (a b : Nat) :
    (match sec with | .X => lzLogical (a ^^^ b) | .Z => lxLogical (a ^^^ b)) =
    (match sec with | .X => lzLogical a | .Z => lxLogical a) ^^^
    (match sec with | .X => lzLogical b | .Z => lxLogical b) := by
  cases sec with
  | X => exact lzLogical_xor a b
  | Z => exact lxLogical_xor a b

private theorem obsFn_zero (sec : Sector) :
    (match sec with | .X => lzLogical 0 | .Z => lxLogical 0) = 0 := by
  cases sec <;> decide +kernel

private theorem obsFn_xorList (sec : Sector) (xs : List Nat) :
    sectorObs sec (xorList xs) = xorList (xs.map (sectorObs sec)) := by
  induction xs with
  | nil => exact obsFn_zero sec
  | cons x xs ih =>
    rw [xorList_cons, List.map_cons, xorList_cons, ← ih]
    cases sec with
    | X => exact lzLogical_xor x (xorList xs)
    | Z => exact lxLogical_xor x (xorList xs)

private theorem bwdCheckStencilRev_extract (sec : Sector) (keys : Vec180 Nat) (kt : KeyTrie)
    (ops : List Op) (hwf : ∀ op ∈ ops, op.wfR 108) (S : Vec144 Nat)
    (hchk : bwdCheckStencilRev sec keys kt ops.reverse S = true)
    (idx : Nat) (f : PhysFault) (hidx : idx < ops.length) :
    let op := ops.getD idx (Op.idle 0 false)
    let m := opFaultMask sec op f
    m = 0 ∨ checkStencilSig keys kt (evalSens S (execFwd sec ops (singleMaskAt idx m) 0 0).1 ^^^
                                     (execFwd sec ops (singleMaskAt idx m) 0 0).2) = true := by
  have hsingle_eval : ∀ (ops' : List Op) (hwf' : ∀ op ∈ ops', op.wfR 108) (S' : Vec144 Nat)
      (hchk' : bwdCheckStencilRev sec keys kt ops'.reverse S' = true) (k : Nat) (hk : k < ops'.length),
      let op := ops'.getD k (Op.idle 0 false)
      let m := opFaultMask sec op f
      m = 0 ∨ checkStencilSig keys kt (evalSens S' (execFwd sec ops' (singleMaskAt k m) 0 0).1 ^^^
                                       (execFwd sec ops' (singleMaskAt k m) 0 0).2) = true := by
    intro ops' hwf' S' hchk' k hk
    dsimp only
    -- Reuse `fwd_eq_bwd_history` on `singleMaskAt k m`!
    have hbwd := fwd_eq_bwd_history sec ops' hwf' (singleMaskAt k (opFaultMask sec (ops'.getD k (Op.idle 0 false)) f)) S' 0 0
    rw [evalSens_zero, Nat.zero_xor, Nat.zero_xor] at hbwd
    rw [hbwd]
    -- Show `bwdEvalHistory` on `singleMaskAt k m` evaluates to `evalSens S_at_k m`!
    have hgo : ∀ (xs : List Op), (∀ op ∈ xs, op.wfR 108) → ∀ (T : Vec144 Nat) (j : Nat) (hj : j < xs.length),
        bwdCheckStencilRev sec keys kt xs.reverse T = true →
        let m := opFaultMask sec (xs.getD j (Op.idle 0 false)) f
        m = 0 ∨ checkStencilSig keys kt (bwdEvalHistory sec xs (singleMaskAt j m) T).2 = true := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hj; simp at hj
      | cons x xs ih =>
        intro hwf_cons T j hj hok
        have hwf_x : x.wfR 108 := hwf_cons x (List.mem_cons_self ..)
        have hwf_xs : ∀ o ∈ xs, o.wfR 108 := fun o ho => hwf_cons o (List.mem_cons_of_mem x ho)
        simp only [List.reverse_cons] at hok
        -- Split `bwdCheckStencilRev` over `xs.reverse ++ [x]`
        have hrev_app : ∀ (ys zs : List Op) (U : Vec144 Nat),
            bwdCheckStencilRev sec keys kt (ys ++ zs) U = true →
            bwdCheckStencilRev sec keys kt ys U = true ∧
            bwdCheckStencilRev sec keys kt zs (ys.foldl (fun acc o => stepBwd sec o acc) U) = true := by
          intro ys; induction ys with
          | nil => intro zs U h; exact ⟨rfl, h⟩
          | cons y ys ihy =>
            intro zs U h
            simp only [List.cons_append, bwdCheckStencilRev] at h ⊢
            cases hfb : opFaultBefore y
            · simp only [hfb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
              have ⟨h1, h2⟩ := ihy zs (stepBwd sec y U) h.2
              exact ⟨⟨h.1, h1⟩, h2⟩
            · simp only [hfb, ↓reduceIte, Bool.and_eq_true] at h ⊢
              have ⟨h1, h2⟩ := ihy zs (stepBwd sec y U) h.2
              exact ⟨⟨h.1, h1⟩, h2⟩
        have ⟨hxs_ok, hx_ok⟩ := hrev_app xs.reverse [x] T hok
        have hfold_eq : ∀ (ys : List Op) (ms' : List Nat) (U : Vec144 Nat),
            (bwdEvalHistory sec ys ms' U).1 = ys.reverse.foldl (fun acc o => stepBwd sec o acc) U := by
          intro ys; induction ys with
          | nil => intro _ _; rfl
          | cons y ys ihy =>
            intro ms' U
            cases ms' <;> simp [bwdEvalHistory, List.reverse_cons, ihy]
        have hx_wf : x.wfR 108 := hwf_x
        cases j with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, singleMaskAt,
            List.replicate_zero, List.nil_append, bwdEvalHistory, List.headD_cons, List.tail_cons]
          have hxs0 : (bwdEvalHistory sec xs [] T).2 = 0 := by
            have hind : ∀ (ys : List Op) (U : Vec144 Nat), (bwdEvalHistory sec ys [] U).2 = 0 := by
              intro ys; induction ys with
              | nil => intro _; rfl
              | cons y ys ihy => intro U; simp [bwdEvalHistory, evalSens_zero, ihy]
            exact hind xs T
          rw [hxs0, Nat.xor_zero, hfold_eq xs [] T]
          let U := xs.reverse.foldl (fun acc o => stepBwd sec o acc) T
          simp only [bwdCheckStencilRev, Bool.and_true] at hx_ok
          have hop_check : ∀ (S_use : Vec144 Nat), checkOpStencil sec keys kt S_use x = true →
              opFaultMask sec x f = 0 ∨ checkStencilSig keys kt (evalSens S_use (opFaultMask sec x f)) = true := by
            intro S_use hcop
            cases x with
            | cnot ctrl tgt noisy =>
              rcases hx_wf with ⟨hctrl, htgt, _⟩
              cases noisy
              · left; cases f <;> rfl
              · simp only [checkOpStencil, Bool.and_eq_true] at hcop
                cases f with
                | none | single _ => left; rfl
                | pair p1 p2 =>
                  simp only [opFaultMask]
                  cases p1.sectorBit sec <;> cases p2.sectorBit sec <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · left; rfl
                  · right; rw [Nat.zero_xor, evalSens_single S_use tgt htgt]; exact hcop.1.2
                  · right; rw [Nat.xor_zero, evalSens_single S_use ctrl hctrl]; exact hcop.1.1
                  · right; rw [evalSens_xor, evalSens_single S_use ctrl hctrl, evalSens_single S_use tgt htgt]; exact hcop.2
            | idle q noisy =>
              cases noisy
              · left; cases f <;> rfl
              · cases f with
                | none | pair _ _ => left; rfl
                | single p =>
                  simp only [opFaultMask]
                  cases p.sectorBit sec <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · left; trivial
                  · right; rw [evalSens_single S_use q hx_wf]; exact hcop
            | prepX j noisy =>
              have hj144 : xAncWire j < 144 := by simp [Op.wfR] at hx_wf; simp [xAncWire]; omega
              cases noisy
              · left; cases f <;> rfl
              · cases sec with
                | X => left; cases f <;> rfl
                | Z =>
                  cases f with
                  | none | pair _ _ => left; rfl
                  | single p =>
                    simp only [opFaultMask]
                    cases p.zBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · left; trivial
                    · right; rw [evalSens_single S_use (xAncWire j) hj144]; exact hcop
            | prepZ j noisy =>
              have hj144 : zAncWire j < 144 := by simp [Op.wfR] at hx_wf; simp [zAncWire]; omega
              cases noisy
              · left; cases f <;> rfl
              · cases sec with
                | Z => left; cases f <;> rfl
                | X =>
                  cases f with
                  | none | pair _ _ => left; rfl
                  | single p =>
                    simp only [opFaultMask]
                    cases p.xBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · left; trivial
                    · right; rw [evalSens_single S_use (zAncWire j) hj144]; exact hcop
            | measX j b noisy =>
              have hj144 : xAncWire j < 144 := by simp [Op.wfR] at hx_wf; simp [xAncWire]; omega
              cases noisy
              · left; cases f <;> rfl
              · cases sec with
                | X => left; cases f <;> rfl
                | Z =>
                  cases f with
                  | none | pair _ _ => left; rfl
                  | single p =>
                    simp only [opFaultMask]
                    cases p.zBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · left; trivial
                    · right; rw [evalSens_single S_use (xAncWire j) hj144]; exact hcop
            | measZ j b noisy =>
              have hj144 : zAncWire j < 144 := by simp [Op.wfR] at hx_wf; simp [zAncWire]; omega
              cases noisy
              · left; cases f <;> rfl
              · cases sec with
                | Z => left; cases f <;> rfl
                | X =>
                  cases f with
                  | none | pair _ _ => left; rfl
                  | single p =>
                    simp only [opFaultMask]
                    cases p.xBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · left; trivial
                    · right; rw [evalSens_single S_use (zAncWire j) hj144]; exact hcop
          cases hfb : opFaultBefore x
          · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hx_ok ⊢
            exact hop_check U hx_ok
          · simp only [hfb, ↓reduceIte] at hx_ok ⊢
            exact hop_check (stepBwd sec x U) hx_ok
        | succ j' =>
          dsimp only
          simp only [List.getD, List.getElem?_cons_succ, singleMaskAt, List.replicate_succ, List.cons_append,
            bwdEvalHistory, List.headD_cons, List.tail_cons]
          have hsub := ih hwf_xs T j' (Nat.lt_of_succ_lt_succ hj) hxs_ok
          dsimp only [List.getD] at hsub
          rcases hsub with hm0 | hsig
          · left; exact hm0
          · right
            cases hfb : opFaultBefore x
            · simp only [hfb, Bool.false_eq_true, ↓reduceIte, evalSens_zero, Nat.zero_xor]
              exact hsig
            · simp only [hfb, ↓reduceIte, evalSens_zero, Nat.zero_xor]
              exact hsig
    exact hgo ops' hwf' S' k hk hchk'
  exact hsingle_eval ops hwf S hchk idx hidx

/-- Exact propagation of one noiseless cycle on a state `st < 2^144` with clean Z-ancillas (`zAnc = 0`),
    for `ibmStandardSchedule` using `checkTailCycleBasis`. -/
private theorem noiseless_cycle_action_std (sec : Sector) (c : Nat) (st : Nat)
    (hst : st < 2 ^ 144) (hz : ∀ j < 36, st.testBit (zAncWire j) = false) :
    let res := execFwd sec (ibmCycle ibmStandardSchedule c false) [] st 0
    res.1 < 2 ^ 144 ∧
    (∀ j < 36, res.1.testBit (zAncWire j) = false) ∧
    (res.1 &&& ((1 <<< 72) - 1)) = (st &&& ((1 <<< 72) - 1)) ∧
    res.2 = (sectorSyn sec (st &&& ((1 <<< 72) - 1)) <<< (36 * c)) := by
  have hshift := ibmCycle_shift_meas_masks sec ibmStandardSchedule c false [] st
  have hbasis : checkTailCycleBasis sec ibmStandardSchedule = true := by
    cases sec
    · exact tailBasis_X_ok
    · exact tailBasis_Z_ok
  have hsyn0 : sectorSyn sec 0 = 0 := sectorSyn_zero sec
  have hsyn_xor := sectorSyn_xor sec
  -- Linearity over the 144 bits of `st` using `hbasis`
  have hcyc0 : ((execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st 0).1 &&& ((1 <<< 72) - 1)) = (st &&& ((1 <<< 72) - 1)) ∧
      (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st 0).2 = sectorSyn sec (st &&& ((1 <<< 72) - 1)) := by
    have hdata_xor : ∀ a b,
        ((execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] (a ^^^ b) 0).1 &&& ((1 <<< 72) - 1)) =
        ((execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] a 0).1 &&& ((1 <<< 72) - 1)) ^^^
        ((execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] b 0).1 &&& ((1 <<< 72) - 1)) := by
      intro a b
      have hx := execFwd_xor sec (ibmCycle ibmStandardSchedule 0 false) [] [] a 0 b 0
      simp only [xorMasks, Nat.xor_zero] at hx; rw [hx]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
      cases ((1 <<< 72) - 1).testBit i <;> simp
    have hand_xor : ∀ a b, ((a ^^^ b) &&& ((1 <<< 72) - 1)) = (a &&& ((1 <<< 72) - 1)) ^^^ (b &&& ((1 <<< 72) - 1)) := by
      intro a b; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
      cases ((1 <<< 72) - 1).testBit i <;> simp
    unfold checkTailCycleBasis at hbasis
    simp only [Bool.and_eq_true] at hbasis
    have hfold : ∀ k ≤ 144,
        let x := (List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0
        ((execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] x 0).1 &&& ((1 <<< 72) - 1)) = (x &&& ((1 <<< 72) - 1)) ∧
        (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] x 0).2 = sectorSyn sec (x &&& ((1 <<< 72) - 1)) := by
      intro k hk; induction k with
      | zero => simp [execFwd_zero, hsyn0]
      | succ k ih =>
        have ih' := ih (Nat.le_of_lt hk)
        clear ih
        dsimp only
        rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        cases htb : st.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
        · simp only [↓reduceIte]
          have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
          by_cases hk72 : k < 72
          · have hb := allRange_sound 72 _ hbasis.1 k hk72
            simp only [Bool.and_eq_true, beq_iff_eq] at hb
            have hbit_mask : (1 <<< k) &&& ((1 <<< 72) - 1) = 1 <<< k := by
              rw [h1shl72, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hk72
            constructor
            · rw [hdata_xor, hand_xor, hbit_mask, ih'.1, hb.1]
            · have hx := execFwd_xor sec (ibmCycle ibmStandardSchedule 0 false) [] []
                ((List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0) 0 (1 <<< k) 0
              simp only [xorMasks, Nat.xor_zero] at hx
              rw [hx, hand_xor, hbit_mask, hsyn_xor, ih'.2]
              have hb2 : (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] (1 <<< k) 0).2 =
                  sectorSyn sec (1 <<< k) := by
                cases sec <;> exact hb.2
              rw [hb2]
          · by_cases hk108 : k < 108
            · exfalso
              have hzk := hz (k - 72) (by omega)
              have heq : zAncWire (k - 72) = k := by simp [zAncWire]; omega
              rw [heq, htb] at hzk; cases hzk
            · have hj : k - 108 < 36 := by omega
              have heq : xAncWire (k - 108) = k := by simp [xAncWire]; omega
              have hb := allRange_sound 36 _ hbasis.2 (k - 108) hj
              simp only [Bool.and_eq_true, beq_iff_eq, heq] at hb
              have hbit_zero : (1 <<< k) &&& ((1 <<< 72) - 1) = 0 := by
                apply Nat.eq_of_testBit_eq; intro i
                rw [Nat.testBit_and, h1shl72, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.zero_testBit]
                by_cases hi : i < 72
                · have hlt : ¬ k ≤ i := by omega
                  simp [hi, hlt]
                · simp [hi]
              constructor
              · rw [hdata_xor, hand_xor, hbit_zero, ih'.1, hb.1]
              · have hx := execFwd_xor sec (ibmCycle ibmStandardSchedule 0 false) [] []
                  ((List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0) 0 (1 <<< k) 0
                simp only [xorMasks, Nat.xor_zero] at hx
                rw [hx, hand_xor, hbit_zero, Nat.xor_zero, ih'.2, hb.2, Nat.xor_zero]
    have h144 := hfold 144 (Nat.le_refl 144)
    rw [← nat_eq_xor_bits 144 st hst] at h144
    exact h144
  -- State `< 2^144` and `zAnc = 0` after cycle `c`
  have hlt144 : (execFwd sec (ibmCycle ibmStandardSchedule c false) [] st 0).1 < 2 ^ 144 := by
    have hwf := ibmCycle_std_wf c false (36 * (c + 1)) (Nat.le_refl _)
    have hstep : ∀ (ops : List Op), (∀ op ∈ ops, op.wfR (36 * (c + 1))) → ∀ s r, s < 2 ^ 144 → (execFwd sec ops [] s r).1 < 2 ^ 144 := by
      intro ops; induction ops with
      | nil => intro _ _ _ hs; exact hs
      | cons op ops ih =>
        intro hw s r hs
        have hop := hw op (List.mem_cons_self ..)
        have hops := fun o ho => hw o (List.mem_cons_of_mem op ho)
        apply ih hops
        have h1shl : ∀ q < 144, (1 : Nat) <<< q < 2 ^ 144 := fun q hq => by
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
        cases op with
        | cnot ctrl tgt _ =>
          rcases hop with ⟨hc, ht, _⟩
          cases sec <;> simp only [stepOp] <;> split
          · exact Nat.xor_lt_two_pow hs (h1shl tgt ht)
          · exact hs
          · exact Nat.xor_lt_two_pow hs (h1shl ctrl hc)
          · exact hs
        | prepX j _ =>
          simp only [Op.wfR] at hop; simp only [stepOp]; split
          · exact Nat.xor_lt_two_pow hs (h1shl (xAncWire j) (by simp [xAncWire]; omega))
          · exact hs
        | prepZ j _ =>
          simp only [Op.wfR] at hop; simp only [stepOp]; split
          · exact Nat.xor_lt_two_pow hs (h1shl (zAncWire j) (by simp [zAncWire]; omega))
          · exact hs
        | measX _ _ _ | measZ _ _ _ | idle _ _ => cases sec <;> exact hs
    exact hstep _ hwf st 0 hst
  have hz_out : ∀ j < 36, (execFwd sec (ibmCycle ibmStandardSchedule c false) [] st 0).1.testBit (zAncWire j) = false := by
    have hsplit : ∃ body, ibmCycle ibmStandardSchedule c false = body ++ (List.range 36).map (fun j => Op.prepZ j false) := by
      unfold ibmCycle; exact ⟨_, rfl⟩
    obtain ⟨body, hbody⟩ := hsplit
    rw [hbody, execFwd_append_ar]; simp only [List.take_nil, List.drop_nil]
    have hprepZ : ∀ n ≤ 36, ∀ s r, ∀ j < n,
        (execFwd sec ((List.range n).map (fun k => Op.prepZ k false)) [] s r).1.testBit (zAncWire j) = false := by
      intro n hn; induction n with
      | zero => intro _ _ j hj; omega
      | succ n ih =>
        intro s r j hj
        rw [List.range_succ, List.map_append, execFwd_append_ar]
        simp only [List.take_nil, List.drop_nil, List.map_cons, List.map_nil, execFwd, stepOp]
        by_cases hjn : j = n
        · subst hjn; split
          · rename_i htb; rw [Nat.testBit_xor, htb, Nat.testBit_shiftLeft]; simp
          · rename_i htb; simpa using htb
        · have hprev := ih (Nat.le_of_lt hn) s r j (by omega)
          split
          · rw [Nat.testBit_xor, hprev, Nat.testBit_shiftLeft]
            have hne : zAncWire j ≠ zAncWire n := by simp [zAncWire]; omega
            by_cases hle : zAncWire n ≤ zAncWire j
            · have hsub : zAncWire j - zAncWire n ≠ 0 := by omega
              cases hm : zAncWire j - zAncWire n with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
            · simp [hle]
          · exact hprev
    exact hprepZ 36 (Nat.le_refl 36) _ _
  exact ⟨hlt144, hz_out, by rw [hshift.1, hcyc0.1], by rw [hshift.2, hcyc0.2]⟩

/-- Running `m` consecutive noiseless cycles `t0, t0+1, ..., t0+m-1` on `(st, 0)` with clean Z-ancillas
    preserves data bits and writes `synFn(data)` into every cycle `j ∈ [t0, t0+m)`. -/
private theorem noiseless_tail_repeat_std (sec : Sector) (t0 m : Nat) (st : Nat)
    (hst : st < 2 ^ 144) (hz : ∀ j < 36, st.testBit (zAncWire j) = false) :
    let ops := (List.range m).flatMap (fun t => ibmCycle ibmStandardSchedule (t0 + t) false)
    let res := execFwd sec ops [] st 0
    (res.1 &&& ((1 <<< 72) - 1)) = (st &&& ((1 <<< 72) - 1)) ∧
    ∀ j b, b < 36 → res.2.testBit (36 * j + b) =
      (decide (t0 ≤ j ∧ j < t0 + m) && (sectorSyn sec (st &&& ((1 <<< 72) - 1))).testBit b) := by
  have hsyn_lt36 := sectorSyn_lt36 sec
  induction m generalizing t0 st with
  | zero =>
    dsimp only
    simp only [List.range_zero, List.flatMap_nil, execFwd, Nat.zero_testBit, Nat.add_zero]
    refine ⟨trivial, fun j b _ => ?_⟩
    have hnot : ¬ (t0 ≤ j ∧ j < t0) := by omega
    simp [hnot]
  | succ m ih =>
    have hstep := noiseless_cycle_action_std sec t0 st hst hz
    let st1 := (execFwd sec (ibmCycle ibmStandardSchedule t0 false) [] st 0).1
    let r0 := (execFwd sec (ibmCycle ibmStandardSchedule t0 false) [] st 0).2
    have hsplit : (List.range (m + 1)).flatMap (fun t => ibmCycle ibmStandardSchedule (t0 + t) false) =
        ibmCycle ibmStandardSchedule t0 false ++
        (List.range m).flatMap (fun t => ibmCycle ibmStandardSchedule (t0 + 1 + t) false) := by
      have hfn : (fun a : Nat => ibmCycle ibmStandardSchedule (t0 + a.succ) false) =
          (fun t => ibmCycle ibmStandardSchedule (t0 + 1 + t) false) := by
        funext t; rw [show t0 + t.succ = t0 + 1 + t by omega]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
      rw [hfn]
    have hih := ih (t0 + 1) st1 hstep.1 hstep.2.1
    dsimp only
    rw [hsplit, execFwd_append_ar]; simp only [List.take_nil, List.drop_nil]
    rw [execFwd_noiseless_rec_shift_ar]
    refine ⟨?_, ?_⟩
    · rw [hih.1, hstep.2.2.1]
    · intro j b hb
      rw [Nat.testBit_xor, hih.2 j b hb, hstep.2.2.1, hstep.2.2.2, Nat.testBit_shiftLeft]
      by_cases hjeq : j = t0
      · subst j
        have hnot : ¬ (t0 + 1 ≤ t0 ∧ t0 < t0 + 1 + m) := by omega
        have hok : t0 ≤ t0 ∧ t0 < t0 + (m + 1) := by omega
        have hle : 36 * t0 ≤ 36 * t0 + b := by omega
        have hsub : 36 * t0 + b - 36 * t0 = b := by omega
        simp [hnot, hok, hle, hsub]
      · have hr0_b : (sectorSyn sec (st &&& ((1 <<< 72) - 1))).testBit (36 * j + b - 36 * t0) = false ∨ ¬ 36 * t0 ≤ 36 * j + b := by
          by_cases hlt : j < t0
          · right; omega
          · left
            have hge36 : 36 ≤ 36 * j + b - 36 * t0 := by omega
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hsyn_lt36 _) (Nat.pow_le_pow_right (by omega) hge36))
        have hr0_false : (decide (36 * t0 ≤ 36 * j + b) && (sectorSyn sec (st &&& ((1 <<< 72) - 1))).testBit (36 * j + b - 36 * t0)) = false := by
          rcases hr0_b with h1 | h2
          · rw [h1, Bool.and_false]
          · rw [decide_eq_false h2, Bool.false_and]
        have hiff : (t0 + 1 ≤ j ∧ j < t0 + 1 + m) ↔ (t0 ≤ j ∧ j < t0 + (m + 1)) := by omega
        rw [hr0_false, Bool.false_xor, decide_eq_decide.mpr hiff]

/-- Helper: `ibmBB72CircuitR R std` equals `(List.range (R + 2)).flatMap (fun c => ibmCycle std c (decide (c < R)))`. -/
private theorem ibmBB72CircuitR_eq_range (R : Nat) :
    ibmBB72CircuitR R ibmStandardSchedule =
    (List.range (R + 2)).flatMap (fun c => ibmCycle ibmStandardSchedule c (decide (c < R))) := by
  unfold ibmBB72CircuitR
  rw [List.range_succ, List.flatMap_append, List.range_succ, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hR : decide (R < R) = false := decide_eq_false (Nat.lt_irrefl R)
  have hR1 : decide (R + 1 < R) = false := decide_eq_false (by omega)
  rw [hR, hR1]
  have hfm : ∀ (xs : List Nat) (f g : Nat → List Op), (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
    intro xs f g hfg; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, hfg x (List.mem_cons_self ..), ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]
  congr 1
  apply hfm
  intro c hc
  rw [List.mem_range] at hc
  simp [hc]

private theorem execFwd_range_ignore_noisy (sec : Sector) (R t0 m : Nat) (st rec : Nat) :
    execFwd sec ((List.range m).flatMap (fun t => ibmCycle ibmStandardSchedule (t0 + t) (decide (t0 + t < R)))) [] st rec =
    execFwd sec ((List.range m).flatMap (fun t => ibmCycle ibmStandardSchedule (t0 + t) false)) [] st rec := by
  induction m generalizing t0 st rec with
  | zero => rfl
  | succ m ih =>
    have hfn1 : (fun a : Nat => ibmCycle ibmStandardSchedule (t0 + a.succ) (decide (t0 + a.succ < R))) =
        (fun t => ibmCycle ibmStandardSchedule (t0 + 1 + t) (decide (t0 + 1 + t < R))) := by
      funext t; rw [show t0 + t.succ = t0 + 1 + t by omega]
    have hfn2 : (fun a : Nat => ibmCycle ibmStandardSchedule (t0 + a.succ) false) =
        (fun t => ibmCycle ibmStandardSchedule (t0 + 1 + t) false) := by
      funext t; rw [show t0 + t.succ = t0 + 1 + t by omega]
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, List.flatMap_map, Nat.add_zero]
    rw [hfn1, hfn2]
    rw [execFwd_append_ar, execFwd_append_ar]
    simp only [List.take_nil, List.drop_nil]
    rw [execFwd_ibmCycle_ignore_noisy sec ibmStandardSchedule t0 (decide (t0 < R)) false st rec]
    exact ih (t0 + 1) _ _

/-- **Universal Single-Fault Translation Theorem (`∀ R : Nat`, `c < R`, `k < 720`):**
    Injecting any single fault mask `m` at cycle `c < R`, offset `k < 720` of `ibmBB72CircuitR R std`
    produces the **IDENTICAL** final 72-bit data error (hence identical logical observable) as injecting
    `m` at cycle `0`, offset `k` of `ibmBB72CircuitR 1 std`, and its `36*(R+2)`-bit sparsified detector
    record is **EXACTLY** `(sparsifyDetR 108 res1.2) <<< (36 * c)`! -/
private theorem singleFault_allRounds_eval (R : Nat) (sec : Sector) (c k m : Nat)
    (hc : c < R) (hk : k < 720) (hm : m < 2 ^ 144) :
    let resR := execFwd sec (ibmBB72CircuitR R ibmStandardSchedule) (singleMaskAt (720 * c + k) m) 0 0
    let res1 := execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt k m) 0 0
    (resR.1 &&& ((1 <<< 72) - 1)) = (res1.1 &&& ((1 <<< 72) - 1)) ∧
    sparsifyDetR (36 * (R + 2)) resR.2 = (sparsifyDetR 108 res1.2) <<< (36 * c) := by
  -- Helper: compute result on ANY `R' > c'` with single fault at `(c', k)`
  have heval_gen : ∀ (R' c' : Nat), c' < R' →
      let st0 := (execFwd sec (ibmCycle ibmStandardSchedule 0 true) (singleMaskAt k m) 0 0).1
      let r0 := (execFwd sec (ibmCycle ibmStandardSchedule 0 true) (singleMaskAt k m) 0 0).2
      let st1 := (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).1
      let r1 := (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).2
      let res := execFwd sec (ibmBB72CircuitR R' ibmStandardSchedule) (singleMaskAt (720 * c' + k) m) 0 0
      (res.1 &&& ((1 <<< 72) - 1)) = (st1 &&& ((1 <<< 72) - 1)) ∧
      r0 < 2 ^ 36 ∧ r1 < 2 ^ 36 ∧ sectorSyn sec (st1 &&& ((1 <<< 72) - 1)) < 2 ^ 36 ∧
      ∀ j b, b < 36 → res.2.testBit (36 * j + b) =
        if j < c' then false
        else if j = c' then r0.testBit b
        else if j = c' + 1 then r1.testBit b
        else if j < R' + 2 then (sectorSyn sec (st1 &&& ((1 <<< 72) - 1))).testBit b
        else false := by
    intro R' c' hc'
    -- Split `List.range (R' + 2)` into `[0..c'-1] ++ [c'] ++ [c'+1] ++ [c'+2..R'+1]`
    have hrange_split : List.range (R' + 2) =
        List.range c' ++ [c', c' + 1] ++ (List.range (R' - c')).map (fun t => c' + 2 + t) := by
      have h1 : R' + 2 = c' + 2 + (R' - c') := by omega
      rw [show List.range (R' + 2) = List.range (c' + 2 + (R' - c')) from congrArg List.range h1]
      have hadd : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun t => a + t) := by
        intro a b; induction b with
        | zero => simp
        | succ b ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]; simp
      rw [hadd (c' + 2) (R' - c'), List.range_succ, List.range_succ]; simp [List.append_assoc]
    have hops_split : ibmBB72CircuitR R' ibmStandardSchedule =
        ((List.range c').flatMap (fun j => ibmCycle ibmStandardSchedule j (decide (j < R')))) ++
        (ibmCycle ibmStandardSchedule c' true ++
         (ibmCycle ibmStandardSchedule (c' + 1) (decide (c' + 1 < R')) ++
          (List.range (R' - c')).flatMap (fun t => ibmCycle ibmStandardSchedule (c' + 2 + t) (decide (c' + 2 + t < R'))))) := by
      rw [ibmBB72CircuitR_eq_range R', hrange_split, List.flatMap_append, List.flatMap_append,
          List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
      simp only [decide_eq_true hc', Function.comp_def, List.append_assoc]
    have hpre_len : ((List.range c').flatMap (fun j => ibmCycle ibmStandardSchedule j (decide (j < R')))).length = 720 * c' := by
      have hgo : ∀ n, ((List.range n).flatMap (fun j => ibmCycle ibmStandardSchedule j (decide (j < R')))).length = 720 * n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, ibmCycle_std_length]; omega
      exact hgo c'
    have htake_pre : (singleMaskAt (720 * c' + k) m).take (720 * c') = List.replicate (720 * c') 0 := by
      unfold singleMaskAt
      rw [replicate_add, List.append_assoc, List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_self]
    have hdrop_pre : (singleMaskAt (720 * c' + k) m).drop (720 * c') = singleMaskAt k m := by
      unfold singleMaskAt
      rw [replicate_add, List.append_assoc, List.drop_append_of_le_length (by simp), List.drop_replicate,
          Nat.sub_self, List.replicate_zero, List.nil_append]
    have htake_cur : (singleMaskAt k m).take 720 = singleMaskAt k m := by
      apply List.take_of_length_le; simp [singleMaskAt]; omega
    have hdrop_cur : (singleMaskAt k m).drop 720 = [] := by
      apply List.drop_eq_nil_of_le; simp [singleMaskAt]; omega
    -- Compute `execFwd` step by step across the 4 blocks
    have hpre0 : execFwd sec ((List.range c').flatMap (fun j => ibmCycle ibmStandardSchedule j (decide (j < R'))))
        (List.replicate (720 * c') 0) 0 0 = (0, 0) := by
      rw [execFwd_zero_masks _ _ _ (fun x hx => List.eq_of_mem_replicate hx), execFwd_zero]
    -- `st0 < 2^144`, `r0 < 2^36`, `st1 < 2^144`, `r1 < 2^36`, `zAnc(st1) = 0`
    have hwf0 := ibmCycle_std_wf 0 true 36 (Nat.le_refl _)
    have hwf0f := ibmCycle_std_wf 0 false 36 (Nat.le_refl _)
    have hr0_lt : (execFwd sec (ibmCycle ibmStandardSchedule 0 true) (singleMaskAt k m) 0 0).2 < 2 ^ 36 :=
      execFwd_rec_ltR 36 sec _ hwf0 _ 0 0 (Nat.pow_pos (by omega))
    have hst0_lt : (execFwd sec (ibmCycle ibmStandardSchedule 0 true) (singleMaskAt k m) 0 0).1 < 2 ^ 144 := by
      have hst : ∀ (ops : List Op), (∀ op ∈ ops, op.wfR 36) → ∀ (ms' : List Nat), (∀ v ∈ ms', v < 2 ^ 144) →
          ∀ s r, s < 2 ^ 144 → (execFwd sec ops ms' s r).1 < 2 ^ 144 := by
        intro ops; induction ops with
        | nil => intro _ _ _ _ _ hs; exact hs
        | cons op ops ih =>
          intro hw ms' hms s r hs
          have hop := hw op (List.mem_cons_self ..)
          have hops := fun o ho => hw o (List.mem_cons_of_mem op ho)
          have h1shl : ∀ q < 144, (1 : Nat) <<< q < 2 ^ 144 := fun q hq => by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
          have hstepOp : ∀ s', s' < 2 ^ 144 → (stepOp sec op s' r).1 < 2 ^ 144 := by
            intro s' hs'
            cases op with
            | cnot ctrl tgt _ =>
              rcases hop with ⟨h1, h2, _⟩
              cases sec <;> simp only [stepOp] <;> split
              · exact Nat.xor_lt_two_pow hs' (h1shl tgt h2)
              · exact hs'
              · exact Nat.xor_lt_two_pow hs' (h1shl ctrl h1)
              · exact hs'
            | prepX j _ =>
              simp only [Op.wfR] at hop; simp only [stepOp]; split
              · exact Nat.xor_lt_two_pow hs' (h1shl (xAncWire j) (by simp [xAncWire]; omega))
              · exact hs'
            | prepZ j _ =>
              simp only [Op.wfR] at hop; simp only [stepOp]; split
              · exact Nat.xor_lt_two_pow hs' (h1shl (zAncWire j) (by simp [zAncWire]; omega))
              · exact hs'
            | measX _ _ _ | measZ _ _ _ | idle _ _ => cases sec <;> exact hs'
          cases ms' with
          | nil => exact ih hops [] (fun _ h => nomatch h) _ _ (hstepOp s hs)
          | cons mv mvs =>
            have hmv := hms mv (List.mem_cons_self ..)
            have hmvs := fun v hv => hms v (List.mem_cons_of_mem mv hv)
            apply ih hops mvs hmvs
            cases hfb : opFaultBefore op
            · simp only [stepWithMask, hfb, Bool.false_eq_true, ↓reduceIte]
              exact Nat.xor_lt_two_pow (hstepOp s hs) hmv
            · simp only [stepWithMask, hfb, ↓reduceIte]
              exact hstepOp (s ^^^ mv) (Nat.xor_lt_two_pow hs hmv)
      exact hst _ hwf0 (singleMaskAt k m) (by
        intro v hv; simp only [singleMaskAt, List.mem_append, List.mem_replicate, List.mem_singleton] at hv
        rcases hv with ⟨_, rfl⟩ | rfl; exact Nat.pow_pos (by omega); exact hm) 0 0 (Nat.pow_pos (by omega))
    let st0 := (execFwd sec (ibmCycle ibmStandardSchedule 0 true) (singleMaskAt k m) 0 0).1
    let r0 := (execFwd sec (ibmCycle ibmStandardSchedule 0 true) (singleMaskAt k m) 0 0).2
    have hr1_lt : (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).2 < 2 ^ 36 :=
      execFwd_rec_ltR 36 sec _ hwf0f [] st0 0 (Nat.pow_pos (by omega))
    have hst1_lt : (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).1 < 2 ^ 144 := by
      have hst : ∀ (ops : List Op), (∀ op ∈ ops, op.wfR 36) → ∀ s r, s < 2 ^ 144 → (execFwd sec ops [] s r).1 < 2 ^ 144 := by
        intro ops; induction ops with
        | nil => intro _ _ _ hs; exact hs
        | cons op ops ih =>
          intro hw s r hs
          have hop := hw op (List.mem_cons_self ..)
          have hops := fun o ho => hw o (List.mem_cons_of_mem op ho)
          apply ih hops
          have h1shl : ∀ q < 144, (1 : Nat) <<< q < 2 ^ 144 := fun q hq => by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
          cases op with
          | cnot ctrl tgt _ =>
            rcases hop with ⟨h1, h2, _⟩
            cases sec <;> simp only [stepOp] <;> split
            · exact Nat.xor_lt_two_pow hs (h1shl tgt h2)
            · exact hs
            · exact Nat.xor_lt_two_pow hs (h1shl ctrl h1)
            · exact hs
          | prepX j _ =>
            simp only [Op.wfR] at hop; simp only [stepOp]; split
            · exact Nat.xor_lt_two_pow hs (h1shl (xAncWire j) (by simp [xAncWire]; omega))
            · exact hs
          | prepZ j _ =>
            simp only [Op.wfR] at hop; simp only [stepOp]; split
            · exact Nat.xor_lt_two_pow hs (h1shl (zAncWire j) (by simp [zAncWire]; omega))
            · exact hs
          | measX _ _ _ | measZ _ _ _ | idle _ _ => cases sec <;> exact hs
      exact hst _ hwf0f st0 0 hst0_lt
    have hst1_zAnc : ∀ j < 36, (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).1.testBit (zAncWire j) = false := by
      have hsplit : ∃ body, ibmCycle ibmStandardSchedule 0 false = body ++ (List.range 36).map (fun j => Op.prepZ j false) := by
        unfold ibmCycle; exact ⟨_, rfl⟩
      obtain ⟨body, hbody⟩ := hsplit
      rw [hbody, execFwd_append_ar]; simp only [List.take_nil, List.drop_nil]
      have hprepZ : ∀ n ≤ 36, ∀ s r, ∀ j < n,
          (execFwd sec ((List.range n).map (fun k => Op.prepZ k false)) [] s r).1.testBit (zAncWire j) = false := by
        intro n hn; induction n with
        | zero => intro _ _ j hj; omega
        | succ n ih =>
          intro s r j hj
          rw [List.range_succ, List.map_append, execFwd_append_ar]
          simp only [List.take_nil, List.drop_nil, List.map_cons, List.map_nil, execFwd, stepOp]
          by_cases hjn : j = n
          · subst hjn; split
            · rename_i htb; rw [Nat.testBit_xor, htb, Nat.testBit_shiftLeft]; simp
            · rename_i htb; simpa using htb
          · have hprev := ih (Nat.le_of_lt hn) s r j (by omega)
            split
            · rw [Nat.testBit_xor, hprev, Nat.testBit_shiftLeft]
              have hne : zAncWire j ≠ zAncWire n := by simp [zAncWire]; omega
              by_cases hle : zAncWire n ≤ zAncWire j
              · have hsub : zAncWire j - zAncWire n ≠ 0 := by omega
                cases hm : zAncWire j - zAncWire n with | zero => exact absurd hm hsub | succ t => simp [hle, Nat.testBit_succ]
              · simp [hle]
            · exact hprev
      exact hprepZ 36 (Nat.le_refl 36) _ _
    let st1 := (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).1
    let r1 := (execFwd sec (ibmCycle ibmStandardSchedule 0 false) [] st0 0).2
    have hsyn_lt36 : sectorSyn sec (st1 &&& ((1 <<< 72) - 1)) < 2 ^ 36 := sectorSyn_lt36 sec _
    have htail := noiseless_tail_repeat_std sec (c' + 2) (R' - c') st1 hst1_lt hst1_zAnc
    have hcur_sh := ibmCycle_shift_meas_masks sec ibmStandardSchedule c' true (singleMaskAt k m) 0
    have hnxt_sh := ibmCycle_shift_meas_masks sec ibmStandardSchedule (c' + 1) false [] st0
    have hres_eval : execFwd sec (ibmBB72CircuitR R' ibmStandardSchedule) (singleMaskAt (720 * c' + k) m) 0 0 =
        let tRes := execFwd sec ((List.range (R' - c')).flatMap (fun t => ibmCycle ibmStandardSchedule (c' + 2 + t) false)) [] st1 0
        (tRes.1, ((r0 <<< (36 * c')) ^^^ (r1 <<< (36 * (c' + 1)))) ^^^ tRes.2) := by
      rw [hops_split, execFwd_append_ar]; dsimp only
      rw [hpre_len, htake_pre, hdrop_pre, hpre0]
      rw [execFwd_append_ar]; dsimp only
      rw [ibmCycle_std_length, htake_cur, hdrop_cur, hcur_sh.1, hcur_sh.2]
      rw [execFwd_append_ar]; simp only [List.take_nil, List.drop_nil]
      dsimp only [st0, r0, st1, r1] at hnxt_sh ⊢
      rw [execFwd_ibmCycle_ignore_noisy sec ibmStandardSchedule (c' + 1) _ false,
          execFwd_noiseless_rec_shift_ar sec (ibmCycle ibmStandardSchedule (c' + 1) false),
          hnxt_sh.1, hnxt_sh.2, execFwd_range_ignore_noisy, execFwd_noiseless_rec_shift_ar]
    rw [hres_eval]
    refine ⟨htail.1, hr0_lt, hr1_lt, hsyn_lt36, fun j b hb => ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, htail.2 j b hb]
    have hchk_shl : ∀ (v : Nat), v < 2 ^ 36 → ∀ (c0 : Nat),
        (decide (36 * c0 ≤ 36 * j + b) && v.testBit (36 * j + b - 36 * c0)) =
        (if j = c0 then v.testBit b else false) := by
      intro v hv c0
      by_cases hjeq : j = c0
      · subst hjeq
        have hle : 36 * j ≤ 36 * j + b := by omega
        have hsub : 36 * j + b - 36 * j = b := by omega
        simp [hle, hsub]
      · by_cases hlt : j < c0
        · have : ¬ 36 * c0 ≤ 36 * j + b := by omega
          simp [hjeq, this]
        · have hge36 : 36 ≤ 36 * j + b - 36 * c0 := by omega
          have h0 : v.testBit (36 * j + b - 36 * c0) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hge36))
          simp [hjeq, h0]
    rw [hchk_shl r0 hr0_lt c', hchk_shl r1 hr1_lt (c' + 1)]
    have hadd_eq : c' + 2 + (R' - c') = R' + 2 := by omega
    rw [hadd_eq]
    by_cases hlt : j < c'
    · have h1 : j ≠ c' := by omega
      have h2 : j ≠ c' + 1 := by omega
      have h3 : ¬ (c' + 2 ≤ j ∧ j < R' + 2) := by omega
      simp [hlt, h1, h2, h3]
    · by_cases heq0 : j = c'
      · subst heq0
        have h3 : ¬ (j + 2 ≤ j ∧ j < R' + 2) := by omega
        simp [Nat.lt_irrefl, h3, Bool.xor_false, Bool.false_xor]; rfl
      · by_cases heq1 : j = c' + 1
        · subst heq1
          have h3 : ¬ (c' + 2 ≤ c' + 1 ∧ c' + 1 < R' + 2) := by omega
          simp [hlt, heq0, h3, Bool.xor_false, Bool.false_xor]; rfl
        · by_cases hltR : j < R' + 2
          · have hok : c' + 2 ≤ j ∧ j < R' + 2 := by omega
            simp [hlt, heq0, heq1, hltR, hok, Bool.xor_false, Bool.false_xor]; rfl
          · have hno : ¬ (c' + 2 ≤ j ∧ j < R' + 2) := by omega
            simp [hlt, heq0, heq1, hltR, hno]
  have hR := heval_gen R c hc
  have h1 := heval_gen 1 0 (by omega)
  dsimp only at hR h1
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  refine ⟨hR.1.trans h1.1.symm, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  generalize hj_def : i / 36 = j
  generalize hb_def : i % 36 = b
  have hi_eq : i = 36 * j + b := by omega
  have hb : b < 36 := by rw [← hb_def]; exact Nat.mod_lt i (by omega)
  clear hj_def hb_def
  have h1shlR : (1 : Nat) <<< (36 * (R + 2)) = 2 ^ (36 * (R + 2)) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hi_eq]
  unfold sparsifyDetR
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, h1shlR, h1shl108, Nat.testBit_two_pow_sub_one]
  by_cases hj_lo : j < c
  · have hltR : 36 * j + b < 36 * (R + 2) := by omega
    have hnot_ge : ¬ 36 * c ≤ 36 * j + b := by omega
    have hr_cur := hR.2.2.2.2 j b hb
    simp only [hj_lo, ↓reduceIte] at hr_cur
    by_cases hj0 : j = 0
    · subst hj0
      have hnot36 : ¬ 36 ≤ b := by omega
      simp only [Nat.mul_zero, Nat.zero_add] at hr_cur hltR hnot_ge ⊢
      simp [hltR, hnot_ge, hr_cur, hnot36]
    · have hge36 : 36 ≤ 36 * j + b := by omega
      have hsub36 : 36 * j + b - 36 = 36 * (j - 1) + b := by omega
      have hr_prev := hR.2.2.2.2 (j - 1) b hb
      have hlt_prev : j - 1 < c := by omega
      simp only [hlt_prev, ↓reduceIte] at hr_prev
      simp [hltR, hnot_ge, hr_cur, hge36, hsub36, hr_prev]
  · have hge_c : 36 * c ≤ 36 * j + b := by omega
    have hsub_c : 36 * j + b - 36 * c = 36 * (j - c) + b := by omega
    rw [decide_eq_true hge_c, Bool.true_and, hsub_c]
    by_cases hjc0 : j = c
    · subst hjc0
      have hltR : 36 * j + b < 36 * (R + 2) := by omega
      have hr_cur := hR.2.2.2.2 j b hb
      simp only [Nat.lt_irrefl, ↓reduceIte] at hr_cur
      have h1_cur := h1.2.2.2.2 0 b hb
      simp only [Nat.lt_irrefl, ↓reduceIte] at h1_cur
      have hsub0 : j - j = 0 := Nat.sub_self j
      have hlt108 : 36 * 0 + b < 108 := by omega
      have hnot36_0 : ¬ 36 ≤ 36 * 0 + b := by omega
      rw [hsub0, decide_eq_true hltR, decide_eq_true hlt108, decide_eq_false hnot36_0]
      by_cases hj0 : j = 0
      · subst hj0
        have hnot36_b : ¬ 36 ≤ b := by omega
        simp only [Nat.mul_zero, Nat.zero_add] at hr_cur h1_cur ⊢
        simp [hr_cur, h1_cur, hnot36_b]
      · have hge36 : 36 ≤ 36 * j + b := by omega
        have hsub36 : 36 * j + b - 36 = 36 * (j - 1) + b := by omega
        have hr_prev := hR.2.2.2.2 (j - 1) b hb
        have hlt_prev : j - 1 < j := by omega
        simp only [hlt_prev, ↓reduceIte] at hr_prev
        rw [hr_cur, h1_cur]; simp [hge36, hsub36, hr_prev]
    · by_cases hjc1 : j = c + 1
      · subst hjc1
        have hltR : 36 * (c + 1) + b < 36 * (R + 2) := by omega
        have hge36 : 36 ≤ 36 * (c + 1) + b := by omega
        have hsub36 : 36 * (c + 1) + b - 36 = 36 * c + b := by omega
        have hsub1 : c + 1 - c = 1 := by omega
        have hlt108 : 36 * 1 + b < 108 := by omega
        have hge36_1 : 36 ≤ 36 * 1 + b := by omega
        have hsub36_1 : 36 * 1 + b - 36 = 36 * 0 + b := by omega
        have hr_cur := hR.2.2.2.2 (c + 1) b hb
        have hr_prev := hR.2.2.2.2 c b hb
        have h1_cur := h1.2.2.2.2 1 b hb
        have h1_prev := h1.2.2.2.2 0 b hb
        simp only [show ¬ c + 1 < c by omega, show c + 1 ≠ c by omega, ↓reduceIte] at hr_cur
        simp only [Nat.lt_irrefl, ↓reduceIte] at hr_prev h1_prev
        simp only [show ¬ 1 < 0 by omega, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at h1_cur
        rw [hsub1, decide_eq_true hltR, decide_eq_true hlt108, decide_eq_true hge36, hsub36,
            decide_eq_true hge36_1, hsub36_1, hr_cur, hr_prev, h1_cur, h1_prev]
      · by_cases hjc2 : j = c + 2
        · subst hjc2
          have hltR : 36 * (c + 2) + b < 36 * (R + 2) := by omega
          have hge36 : 36 ≤ 36 * (c + 2) + b := by omega
          have hsub36 : 36 * (c + 2) + b - 36 = 36 * (c + 1) + b := by omega
          have hsub2 : c + 2 - c = 2 := by omega
          have hlt108 : 36 * 2 + b < 108 := by omega
          have hge36_2 : 36 ≤ 36 * 2 + b := by omega
          have hsub36_2 : 36 * 2 + b - 36 = 36 * 1 + b := by omega
          have hr_cur := hR.2.2.2.2 (c + 2) b hb
          have hr_prev := hR.2.2.2.2 (c + 1) b hb
          have h1_cur := h1.2.2.2.2 2 b hb
          have h1_prev := h1.2.2.2.2 1 b hb
          simp only [show ¬ c + 2 < c by omega, show c + 2 ≠ c by omega, show c + 2 ≠ c + 1 by omega,
            show c + 2 < R + 2 by omega, ↓reduceIte] at hr_cur
          simp only [show ¬ c + 1 < c by omega, show c + 1 ≠ c by omega, ↓reduceIte] at hr_prev
          simp only [show ¬ 2 < 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
            show (2 : Nat) < 1 + 2 by omega, ↓reduceIte] at h1_cur
          simp only [show ¬ 1 < 0 by omega, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at h1_prev
          rw [hsub2, decide_eq_true hltR, decide_eq_true hlt108, decide_eq_true hge36, hsub36,
              decide_eq_true hge36_2, hsub36_2, hr_cur, hr_prev, h1_cur, h1_prev]
        · have hnot108 : ¬ 36 * (j - c) + b < 108 := by omega
          rw [decide_eq_false hnot108, Bool.and_false, Bool.and_false, Bool.xor_false]
          by_cases hjR : j < R + 2
          · have hltR : 36 * j + b < 36 * (R + 2) := by omega
            have hge36 : 36 ≤ 36 * j + b := by omega
            have hsub36 : 36 * j + b - 36 = 36 * (j - 1) + b := by omega
            have hr_cur := hR.2.2.2.2 j b hb
            have hr_prev := hR.2.2.2.2 (j - 1) b hb
            simp only [show ¬ j < c by omega, hjc0, hjc1, hjR, ↓reduceIte] at hr_cur
            simp only [show ¬ j - 1 < c by omega, show j - 1 ≠ c by omega, show j - 1 ≠ c + 1 by omega,
              show j - 1 < R + 2 by omega, ↓reduceIte] at hr_prev
            rw [decide_eq_true hltR, decide_eq_true hge36, hsub36, hr_cur, hr_prev]
            simp
          · have hnotR : ¬ 36 * j + b < 36 * (R + 2) := by omega
            rw [decide_eq_false hnotR]; simp

/-- Build a 6-round fault history `hist6` of length 4320 placing each `(idx, f)` in `entries` at `idx`. -/
private def setFaults : List (Nat × PhysFault) → List PhysFault → List PhysFault
  | [], arr => arr
  | (idx, f) :: rest, arr => setFaults rest (arr.set idx f)

private theorem setFaults_length (es : List (Nat × PhysFault)) (arr : List PhysFault) :
    (setFaults es arr).length = arr.length := by
  induction es generalizing arr with
  | nil => rfl
  | cons p rest ih => simp only [setFaults, ih, List.length_set]

private theorem physWeight_set_le (arr : List PhysFault) (idx : Nat) (f : PhysFault) :
    physWeight (arr.set idx f) ≤ physWeight arr + 1 := by
  induction arr generalizing idx with
  | nil => simp [physWeight]
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.set, physWeight, List.filter_cons]
      cases f.isActive <;> cases x.isActive <;> simp <;> omega
    | succ idx =>
      simp only [List.set, physWeight, List.filter_cons]
      have h := ih idx
      unfold physWeight at h
      cases x.isActive <;> simp <;> omega

private theorem physWeight_setFaults_le (es : List (Nat × PhysFault)) (arr : List PhysFault) :
    physWeight (setFaults es arr) ≤ physWeight arr + es.length := by
  induction es generalizing arr with
  | nil => simp [setFaults]
  | cons p rest ih =>
    simp only [setFaults, List.length_cons]
    have h1 := ih (arr.set p.1 p.2)
    have h2 := physWeight_set_le arr p.1 p.2
    omega

private theorem physWeight_replicate_none (n : Nat) : physWeight (List.replicate n PhysFault.none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, physWeight, PhysFault.isActive] using ih

private theorem setFaults_getD (es : List (Nat × PhysFault)) (arr : List PhysFault) (i : Nat)
    (hi : i < arr.length) (hnd : (es.map Prod.fst).Nodup) :
    (setFaults es arr).getD i PhysFault.none =
      match es.find? (fun p => p.1 == i) with
      | some (_, f) => f
      | none => arr.getD i PhysFault.none := by
  induction es generalizing arr with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hlen : i < (arr.set p.1 p.2).length := by rw [List.length_set]; exact hi
    rw [setFaults, ih (arr.set p.1 p.2) hlen hnd.2]
    simp only [List.find?_cons]
    by_cases hpi : p.1 = i
    · subst hpi
      have hnone : rest.find? (fun q => q.1 == p.1) = none := by
        cases hf : rest.find? (fun q => q.1 == p.1) with
        | none => rfl
        | some q =>
          have hmem := List.mem_of_find?_eq_some hf
          have hqb : (q.1 == p.1) = true := List.find?_some (p := fun (x : Nat × PhysFault) => x.1 == p.1) hf
          have heq := beq_iff_eq.mp hqb
          exact absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmem) hnd.1
      rw [beq_self_eq_true, hnone]
      simp [List.getD, List.getElem?_set_self hi]
    · have hbf : (p.1 == i) = false := beq_false_of_ne hpi
      rw [hbf]
      cases rest.find? (fun q => q.1 == i) with
      | some _ => rfl
      | none => simp [List.getD, List.getElem?_set_ne hpi]

private theorem foldSyn36_shifted_sparsify108 (c rec N : Nat) (hN : c + 3 ≤ N) :
    foldSyn36 N (sparsifyDetR 108 rec <<< (36 * c)) = ((rec >>> 72) &&& ((1 <<< 36) - 1)) := by
  have h1shl36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdet_lt108 : sparsifyDetR 108 rec < 2 ^ 108 := by
    unfold sparsifyDetR
    apply Nat.xor_lt_two_pow
    · rw [h1shl108, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
    · rw [h1shl108, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hd0_eq : (sparsifyDetR 108 rec &&& ((1 <<< 36) - 1)) = (rec &&& ((1 <<< 36) - 1)) := by
    unfold sparsifyDetR; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 36
    · have h1 : i < 108 := by omega
      have h2 : ¬ 36 ≤ i := by omega
      simp [hi, h1, h2]
    · simp [hi]
  have hd2_eq : ((sparsifyDetR 108 rec >>> 72) &&& ((1 <<< 36) - 1)) =
      (((rec >>> 72) &&& ((1 <<< 36) - 1)) ^^^ ((rec >>> 36) &&& ((1 <<< 36) - 1))) := by
    unfold sparsifyDetR; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 36
    · have h1 : 72 + i < 108 := by omega
      have h2 : 36 ≤ 72 + i := by omega
      have h3 : 72 + i - 36 = 36 + i := by omega
      simp [hi, h1, h2, h3]
    · simp [hi]
  have hchunk : ∀ t, (((sparsifyDetR 108 rec <<< (36 * c)) >>> (36 * t)) &&& ((1 <<< 36) - 1)) =
      if t = c then (rec &&& ((1 <<< 36) - 1))
      else if t = c + 1 then (((rec >>> 36) &&& ((1 <<< 36) - 1)) ^^^ (rec &&& ((1 <<< 36) - 1)))
      else if t = c + 2 then (((rec >>> 72) &&& ((1 <<< 36) - 1)) ^^^ ((rec >>> 36) &&& ((1 <<< 36) - 1)))
      else 0 := by
    intro t; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 36
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, h1shl36,
          Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      by_cases ht0 : t = c
      · rw [ht0]
        have hle : 36 * c ≤ 36 * c + i := by omega
        have hsub : 36 * c + i - 36 * c = i := by omega
        have h0 := congrArg (fun n => n.testBit i) hd0_eq
        rw [Nat.testBit_and, h1shl36, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true] at h0
        simp [hle, hsub, h0]
      · by_cases ht1 : t = c + 1
        · rw [ht1]
          have hle : 36 * c ≤ 36 * (c + 1) + i := by omega
          have hsub : 36 * (c + 1) + i - 36 * c = 36 + i := by omega
          have hne0 : c + 1 ≠ c := by omega
          simp only [hne0, ↓reduceIte, hle, decide_true, Bool.true_and, hsub]
          unfold sparsifyDetR
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, h1shl108, Nat.testBit_two_pow_sub_one,
              decide_eq_true (by omega : 36 + i < 108), Bool.and_true, Bool.and_true,
              Nat.testBit_shiftLeft, decide_eq_true (by omega : 36 ≤ 36 + i), Bool.true_and,
              show 36 + i - 36 = i by omega]
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
              Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true, Bool.and_true]
        · by_cases ht2 : t = c + 2
          · rw [ht2]
            have hle : 36 * c ≤ 36 * (c + 2) + i := by omega
            have hsub : 36 * (c + 2) + i - 36 * c = 72 + i := by omega
            have hne0 : c + 2 ≠ c := by omega
            have hne1 : c + 2 ≠ c + 1 := by omega
            simp only [hne0, hne1, ↓reduceIte, hle, decide_true, Bool.true_and, hsub]
            have h2 := congrArg (fun n => n.testBit i) hd2_eq
            rw [Nat.testBit_and, h1shl36, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
                Nat.testBit_shiftRight] at h2
            exact h2
          · simp only [ht0, ht1, ht2, ↓reduceIte, Nat.zero_testBit]
            by_cases hlt : t < c
            · have : ¬ 36 * c ≤ 36 * t + i := by omega
              simp [this]
            · have hge108 : 108 ≤ 36 * t + i - 36 * c := by omega
              have h0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdet_lt108 (Nat.pow_le_pow_right (by omega) hge108))
              simp [h0]
    · rw [Nat.testBit_and, h1shl36, Nat.testBit_two_pow_sub_one, decide_eq_false hi, Bool.and_false]
      split
      · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hi, Bool.and_false]
      · split
        · rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hi]; simp
        · split
          · rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hi]; simp
          · exact (Nat.zero_testBit i).symm
  unfold foldSyn36
  have hfold_n : ∀ n,
      (List.range n).foldl (fun acc t => acc ^^^ (((sparsifyDetR 108 rec <<< (36 * c)) >>> (36 * t)) &&& ((1 <<< 36) - 1))) 0 =
      (if c < n then (rec &&& ((1 <<< 36) - 1)) else 0) ^^^
      (if c + 1 < n then (((rec >>> 36) &&& ((1 <<< 36) - 1)) ^^^ (rec &&& ((1 <<< 36) - 1))) else 0) ^^^
      (if c + 2 < n then (((rec >>> 72) &&& ((1 <<< 36) - 1)) ^^^ ((rec >>> 36) &&& ((1 <<< 36) - 1))) else 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih, hchunk n]
      by_cases h0 : n = c
      · rw [h0]
        simp [Nat.lt_irrefl, show ¬ c + 1 < c by omega, show ¬ c + 2 < c by omega,
          show ¬ c + 1 < c + 1 by omega, show ¬ c + 2 < c + 1 by omega]
      · by_cases h1 : n = c + 1
        · rw [h1]
          simp [show c + 1 ≠ c by omega, show c < c + 1 by omega, show c < c + 2 by omega,
            Nat.lt_irrefl, show ¬ c + 2 < c + 1 by omega, show ¬ c + 2 < c + 2 by omega,
            show c + 1 < c + 2 by omega]
        · by_cases h2 : n = c + 2
          · rw [h2]
            simp [show c + 2 ≠ c by omega, show c + 2 ≠ c + 1 by omega,
              show c < c + 2 by omega, show c < c + 3 by omega,
              show c + 1 < c + 2 by omega, show c + 1 < c + 3 by omega,
              Nat.lt_irrefl, show c + 2 < c + 3 by omega]
          · have i0 : (c < n + 1) ↔ (c < n) := by omega
            have i1 : (c + 1 < n + 1) ↔ (c + 1 < n) := by omega
            have i2 : (c + 2 < n + 1) ↔ (c + 2 < n) := by omega
            simp [h0, h1, h2, i0, i1, i2]
  rw [hfold_n N]
  have ha0 : c < N := by omega
  have ha1 : c + 1 < N := by omega
  have ha2 : c + 2 < N := by omega
  simp only [ha0, ha1, ha2, ↓reduceIte]
  simp [Nat.xor_comm, nat_xor_cancel_left]

private theorem ibmBB72CircuitR_std_length (R' : Nat) :
    (ibmBB72CircuitR R' ibmStandardSchedule).length = 720 * (R' + 2) := by
  rw [ibmBB72CircuitR_eq_range]
  have hgo : ∀ n, ((List.range n).flatMap (fun c => ibmCycle ibmStandardSchedule c (decide (c < R')))).length = 720 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ibmCycle_std_length]; omega
  exact hgo (R' + 2)

private theorem ibmBB72CircuitR_std_getD (R' c k : Nat) (hc : c < R' + 2) (hk : k < 720) :
    (ibmBB72CircuitR R' ibmStandardSchedule).getD (720 * c + k) (Op.idle 0 false) =
    (ibmCycle ibmStandardSchedule c (decide (c < R'))).getD k (Op.idle 0 false) := by
  rw [ibmBB72CircuitR_eq_range]
  have hsp : List.range (R' + 2) = List.range c ++ [c] ++ (List.range (R' + 2 - c - 1)).map (fun t => c + 1 + t) := by
    have h1 : R' + 2 = c + 1 + (R' + 2 - c - 1) := by omega
    rw [show List.range (R' + 2) = List.range (c + 1 + (R' + 2 - c - 1)) from congrArg List.range h1]
    have hadd : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun t => a + t) := by
      intro a b; induction b with
      | zero => simp
      | succ b ih => rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]; simp
    rw [hadd (c + 1), List.range_succ]
  rw [hsp, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hplen : ((List.range c).flatMap (fun j => ibmCycle ibmStandardSchedule j (decide (j < R')))).length = 720 * c := by
    have hgo : ∀ n, ((List.range n).flatMap (fun j => ibmCycle ibmStandardSchedule j (decide (j < R')))).length = 720 * n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, ibmCycle_std_length]; omega
    exact hgo c
  simp only [List.getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hplen, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [ibmCycle_std_length]; exact hk)]

private theorem opFaultMask_ibmCycle_std_cyc0 (sec : Sector) (c k : Nat) (f : PhysFault) (hk : k < 720) :
    opFaultMask sec ((ibmCycle ibmStandardSchedule c true).getD k (Op.idle 0 false)) f =
    opFaultMask sec ((ibmCycle ibmStandardSchedule 0 true).getD k (Op.idle 0 false)) f := by
  have hmap := ibmCycle_shift_map ibmStandardSchedule c true
  rw [hmap]
  have hlen0 : k < (ibmCycle ibmStandardSchedule 0 true).length := by rw [ibmCycle_std_length]; exact hk
  simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlen0, Option.map_some, Option.getD_some]
  generalize (ibmCycle ibmStandardSchedule 0 true)[k] = o
  cases o with
  | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n =>
    cases n <;> cases f <;> cases sec <;> rfl

/-- Embed a window-bounded (`[cMin .. cMin + 5]`) silent fault cluster of size `≤ 5` into `R = 6`. -/
private theorem embed_window6_obs_zero (sec : Sector)
    (hR6 : ∀ (hist6 : List PhysFault), physWeight hist6 ≤ 5 →
      let ops6 := ibmBB72Circuit ibmStandardSchedule
      let res6 := execFwd sec ops6 (List.zipWith (opFaultMask sec) ops6 hist6) 0 0
      sparsifyDet res6.2 = 0 →
      sectorObs sec res6.1 = 0)
    (hist : List PhysFault) (entries : List (Nat × Nat)) (cMin : Nat)
    (hent_le5 : entries.length ≤ 5)
    (hent_pw : entries.Pairwise (fun a b => a.1 < b.1))
    (hent_props : ∀ e ∈ entries, e.2 < 2 ^ 144 ∧
      e.2 = opFaultMask sec ((ibmCycle ibmStandardSchedule 0 true).getD (e.1 % 720) (Op.idle 0 false))
              (hist.getD e.1 PhysFault.none))
    (hwin : ∀ e ∈ entries, cMin ≤ e.1 / 720 ∧ e.1 / 720 - cMin < 6)
    (hdet0 : xorList (entries.map fun e =>
      sparsifyDetR 108 (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).2 <<<
        (36 * (e.1 / 720))) = 0) :
    xorList (entries.map fun e =>
      sectorObs sec (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).1) = 0 := by
  let shiftedEntries : List (Nat × PhysFault) :=
    entries.map (fun e => (720 * (e.1 / 720 - cMin) + e.1 % 720, hist.getD e.1 PhysFault.none))
  let blank6 := List.replicate nNoisy6 PhysFault.none
  have hblank6_len : blank6.length = 4320 := by
    dsimp only [blank6]; rw [List.length_replicate, nNoisy6_eq]
  let hist6 := setFaults shiftedEntries blank6
  have hhw6 : physWeight hist6 ≤ 5 := by
    have h1 := physWeight_setFaults_le shiftedEntries blank6
    rw [physWeight_replicate_none, Nat.zero_add] at h1
    have hlen_se : shiftedEntries.length = entries.length := by dsimp only [shiftedEntries]; exact List.length_map _
    dsimp only [hist6]; omega
  let ops6 := ibmBB72Circuit ibmStandardSchedule
  let ms6 := List.zipWith (opFaultMask sec) ops6 hist6
  have hms6_decomp : ∀ (es : List (Nat × Nat)),
      (∀ e ∈ es, e ∈ entries) → es.Pairwise (fun a b => a.1 < b.1) →
      let se := es.map (fun e => (720 * (e.1 / 720 - cMin) + e.1 % 720, hist.getD e.1 PhysFault.none))
      let h6 := setFaults se blank6
      let m6 := List.zipWith (opFaultMask sec) ops6 h6
      (execFwd sec ops6 m6 0 0).1 =
        xorList (es.map fun e => (execFwd sec ops6 (singleMaskAt (720 * (e.1 / 720 - cMin) + e.1 % 720) e.2) 0 0).1) ∧
      (execFwd sec ops6 m6 0 0).2 =
        xorList (es.map fun e => (execFwd sec ops6 (singleMaskAt (720 * (e.1 / 720 - cMin) + e.1 % 720) e.2) 0 0).2) := by
    intro es hsub hpw_es
    induction es with
    | nil =>
      have hm0 : ∀ x ∈ List.zipWith (opFaultMask sec) ops6 blank6, x = 0 := by
        intro x hx
        have hmem : ∀ (xs : List Op) (ys : List PhysFault), x ∈ List.zipWith (opFaultMask sec) xs ys →
            (∀ f ∈ ys, f = PhysFault.none) → x = 0 := by
          intro xs; induction xs with
          | nil => intro _ h; simp at h
          | cons o os iho =>
            intro ys h hy; cases ys with
            | nil => simp at h
            | cons y ys =>
              simp only [List.zipWith_cons_cons, List.mem_cons] at h
              rcases h with rfl | h
              · rw [hy y (List.mem_cons_self ..)]
                cases o with | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n => cases n <;> cases sec <;> rfl
              · exact iho ys h (fun f hf => hy f (List.mem_cons_of_mem y hf))
        exact hmem ops6 blank6 hx (fun f hf => List.eq_of_mem_replicate hf)
      simp only [List.map_nil, setFaults, xorList_nil]
      rw [execFwd_zero_masks _ _ _ hm0, execFwd_zero]; exact ⟨rfl, rfl⟩
    | cons e es ih =>
      have he_in := hsub e (List.mem_cons_self ..)
      have hes_in := fun x hx => hsub x (List.mem_cons_of_mem e hx)
      have ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw_es
      have hih := ih hes_in hpw_tl
      let pos := 720 * (e.1 / 720 - cMin) + e.1 % 720
      have hwe := hwin e he_in
      have hpos_lt : pos < 4320 := by dsimp only [pos]; have := Nat.mod_lt e.1 (by omega : 0 < 720); omega
      let se_tl := es.map (fun x => (720 * (x.1 / 720 - cMin) + x.1 % 720, hist.getD x.1 PhysFault.none))
      let h6_tl := setFaults se_tl blank6
      let h6_all := setFaults ((pos, hist.getD e.1 PhysFault.none) :: se_tl) blank6
      have hnd_all : (((pos, hist.getD e.1 PhysFault.none) :: se_tl).map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hm
          simp only [se_tl, List.map_map, List.mem_map] at hm
          rcases hm with ⟨x, hx, hxe⟩
          have hlt_ex := hpw_hd x hx
          have hwx := hwin x (hes_in x hx)
          dsimp only [pos, Function.comp_def] at hxe; omega
        · dsimp only [se_tl]; rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
          refine hpw_tl.imp_of_mem (fun {a b} ha hb hab => ?_)
          have hwa := hwin a (hes_in a ha)
          have hwb := hwin b (hes_in b hb)
          intro heq; dsimp only [Function.comp_def] at heq; omega
      have hnd_tl : (se_tl.map Prod.fst).Nodup := (List.nodup_cons.mp (by simpa using hnd_all)).2
      have hpos_not_tl : se_tl.find? (fun p => p.1 == pos) = none := by
        cases hf : se_tl.find? (fun p => p.1 == pos) with
        | none => rfl
        | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpb : (p.1 == pos) = true := List.find?_some (p := fun (x : Nat × PhysFault) => x.1 == pos) hf
          have heq := beq_iff_eq.mp hpb
          exact absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmem) (List.nodup_cons.mp (by simpa using hnd_all)).1
      have hxm_eq : ∀ i, (List.zipWith (opFaultMask sec) ops6 h6_all).getD i 0 =
          (xorMasks (singleMaskAt pos e.2) (List.zipWith (opFaultMask sec) ops6 h6_tl)).getD i 0 := by
        have hxm_get : ∀ (xs ys : List Nat) (i : Nat),
            (xorMasks xs ys).getD i 0 = xs.getD i 0 ^^^ ys.getD i 0 := by
          intro xs; induction xs with
          | nil => intro ys i; simp [xorMasks, List.getD]
          | cons x xs ihx =>
            intro ys i; cases ys with
            | nil => simp [xorMasks, List.getD]
            | cons y ys =>
              cases i with
              | zero => simp [xorMasks, List.getD]
              | succ i => simp only [xorMasks, List.getD, List.getElem?_cons_succ]; exact ihx ys i
        have hzip_get : ∀ (xs : List Op) (hs : List PhysFault) (i : Nat),
            (List.zipWith (opFaultMask sec) xs hs).getD i 0 =
            if i < xs.length ∧ i < hs.length then opFaultMask sec (xs.getD i (Op.idle 0 false)) (hs.getD i PhysFault.none) else 0 := by
          intro xs; induction xs with
          | nil => intro _ _ ; simp [List.getD]
          | cons x xs ihx =>
            intro hs i; cases hs with
            | nil => simp [List.getD]
            | cons h hs =>
              cases i with
              | zero => simp [List.getD]
              | succ i =>
                simp only [List.zipWith_cons_cons, List.getD, List.getElem?_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
                exact ihx hs i
        have hsm_get : ∀ i, (singleMaskAt pos e.2).getD i 0 = if i = pos then e.2 else 0 := by
          intro i; unfold singleMaskAt; simp only [List.getD]
          by_cases hlt : i < pos
          · rw [List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate]
            simp [hlt, show i ≠ pos by omega]
          · by_cases heq : i = pos
            · subst heq; rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate, Nat.sub_self]; simp
            · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
              have hgt : i - pos ≥ 1 := by omega
              cases hm : i - pos with | zero => omega | succ t => simp [heq]
        intro i
        rw [hxm_get, hzip_get, hzip_get, hsm_get]
        have hlen_all : h6_all.length = 4320 := by dsimp only [h6_all]; rw [setFaults_length, hblank6_len]
        have hlen_tl : h6_tl.length = 4320 := by dsimp only [h6_tl]; rw [setFaults_length, hblank6_len]
        have hlen_ops6 : ops6.length = 5760 := by dsimp only [ops6]; exact ibmBB72CircuitR_std_length 6
        by_cases hi4320 : i < 4320
        · have h1 : i < ops6.length ∧ i < h6_all.length := by omega
          have h2 : i < ops6.length ∧ i < h6_tl.length := by omega
          simp only [h1, h2, and_self, ↓reduceIte]
          have hiblank : i < blank6.length := by omega
          have hg_all := setFaults_getD ((pos, hist.getD e.1 PhysFault.none) :: se_tl) blank6 i hiblank hnd_all
          have hg_tl := setFaults_getD se_tl blank6 i hiblank hnd_tl
          dsimp only [h6_all, h6_tl]; rw [hg_all, hg_tl]
          by_cases hip : i = pos
          · subst hip
            simp only [List.find?_cons, beq_self_eq_true, hpos_not_tl, ↓reduceIte]
            have hrep_none : blank6.getD pos PhysFault.none = PhysFault.none := by
              dsimp only [blank6]; rw [List.getD, List.getElem?_replicate]
              have hp' : pos < nNoisy6 := by rw [nNoisy6_eq]; exact hpos_lt
              simp [hp']
            rw [hrep_none]
            have hm0_none : opFaultMask sec (ops6.getD pos (Op.idle 0 false)) PhysFault.none = 0 := by
              cases ops6.getD pos (Op.idle 0 false) with
              | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n => cases n <;> cases sec <;> rfl
            rw [hm0_none, Nat.xor_zero]
            have hop6 := ibmBB72CircuitR_std_getD 6 (e.1 / 720 - cMin) (e.1 % 720) (by omega) (Nat.mod_lt _ (by omega))
            have hdec6 : decide (e.1 / 720 - cMin < 6) = true := decide_eq_true hwe.2
            dsimp only [ops6, pos]; rw [hop6, hdec6, opFaultMask_ibmCycle_std_cyc0 sec _ _ _ (Nat.mod_lt _ (by omega))]
            exact (hent_props e he_in).2.symm
          · have hbf : (pos == i) = false := beq_false_of_ne (Ne.symm hip)
            simp only [List.find?_cons, hbf, hip, ↓reduceIte, Nat.zero_xor]
        · have h1 : ¬ (i < ops6.length ∧ i < h6_all.length) := by omega
          have h2 : ¬ (i < ops6.length ∧ i < h6_tl.length) := by omega
          have hne : i ≠ pos := by omega
          simp [h1, h2, hne]
      have hlen_m6_all : (List.zipWith (opFaultMask sec) ops6 h6_all).length = 4320 := by
        rw [List.length_zipWith, ibmBB72CircuitR_std_length 6, setFaults_length, hblank6_len]; omega
      have hlen_m6_tl : (List.zipWith (opFaultMask sec) ops6 h6_tl).length = 4320 := by
        rw [List.length_zipWith, ibmBB72CircuitR_std_length 6, setFaults_length, hblank6_len]; omega
      have hlen_xm : (xorMasks (singleMaskAt pos e.2) (List.zipWith (opFaultMask sec) ops6 h6_tl)).length = 4320 := by
        have hxl : ∀ xs ys : List Nat, (xorMasks xs ys).length = max xs.length ys.length := by
          intro xs; induction xs with
          | nil => intro ys; simp [xorMasks]
          | cons x xs ihx => intro ys; cases ys with | nil => simp [xorMasks] | cons y ys => simp [xorMasks, ihx]
        have hsm_len : (singleMaskAt pos e.2).length = pos + 1 := by
          unfold singleMaskAt; rw [List.length_append, List.length_replicate]; rfl
        rw [hxl, hlen_m6_tl, hsm_len]
        exact Nat.max_eq_right hpos_lt
      have hlist_eq : List.zipWith (opFaultMask sec) ops6 h6_all =
          xorMasks (singleMaskAt pos e.2) (List.zipWith (opFaultMask sec) ops6 h6_tl) := by
        apply List.ext_getElem (by rw [hlen_m6_all, hlen_xm])
        intro i h1 h2
        have h := hxm_eq i
        simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] at h
        exact h
      have hfx := execFwd_xor sec ops6 (singleMaskAt pos e.2) (List.zipWith (opFaultMask sec) ops6 h6_tl) 0 0 0 0
      rw [Nat.xor_zero, ← hlist_eq] at hfx
      simp only [List.map_cons, xorList_cons]
      exact ⟨by rw [← hih.1]; exact congrArg Prod.fst hfx,
             by rw [← hih.2]; exact congrArg Prod.snd hfx⟩
  have h6_dec := hms6_decomp entries (fun _ h => h) hent_pw
  have h6_det0 : sparsifyDet (execFwd sec ops6 ms6 0 0).2 = 0 := by
    unfold sparsifyDet
    rw [h6_dec.2, sparsifyDetR_xorList, List.map_map]
    have hmap_sh : (entries.map (sparsifyDetR 288 ∘ fun e =>
          (execFwd sec ops6 (singleMaskAt (720 * (e.1 / 720 - cMin) + e.1 % 720) e.2) 0 0).2)) =
        entries.map (fun e =>
          sparsifyDetR 108 (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).2 <<<
            (36 * (e.1 / 720 - cMin))) := by
      apply List.map_congr_left; intro e he
      have hwe := hwin e he
      have hsf := singleFault_allRounds_eval 6 sec (e.1 / 720 - cMin) (e.1 % 720) e.2 hwe.2 (Nat.mod_lt _ (by omega)) (hent_props e he).1
      exact hsf.2
    rw [hmap_sh]
    have hsh_right : ∀ (xs : List (Nat × Nat)), (∀ e ∈ xs, cMin ≤ e.1 / 720) →
        xorList (xs.map fun e =>
          sparsifyDetR 108 (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).2 <<<
            (36 * (e.1 / 720 - cMin))) =
        (xorList (xs.map fun e =>
          sparsifyDetR 108 (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).2 <<<
            (36 * (e.1 / 720)))) >>> (36 * cMin) := by
      intro xs; induction xs with
      | nil => intro _; simp [xorList]
      | cons e xs ih =>
        intro hge
        have ha := hge e (List.mem_cons_self ..)
        have hxs := ih (fun x hx => hge x (List.mem_cons_of_mem e hx))
        simp only [List.map_cons, xorList_cons, hxs]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
        have h1 : (36 * (e.1 / 720 - cMin) ≤ i) ↔ (36 * (e.1 / 720) ≤ 36 * cMin + i) := by omega
        have h2 : i - 36 * (e.1 / 720 - cMin) = 36 * cMin + i - 36 * (e.1 / 720) := by omega
        simp [h1, h2]
    rw [hsh_right entries (fun e he => (hwin e he).1), hdet0]
    exact Nat.zero_shiftRight _
  have h6_obs : sectorObs sec (execFwd sec ops6 ms6 0 0).1 =
      xorList (entries.map fun e =>
        sectorObs sec (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).1) := by
    rw [h6_dec.1, obsFn_xorList, List.map_map]
    apply congrArg xorList
    apply List.map_congr_left; intro e he
    have hwe := hwin e he
    have hsf := singleFault_allRounds_eval 6 sec (e.1 / 720 - cMin) (e.1 % 720) e.2 hwe.2 (Nat.mod_lt _ (by omega)) (hent_props e he).1
    dsimp only [Function.comp_def]
    rw [sectorObs_mask72 sec, hsf.1, ← sectorObs_mask72 sec]
  rw [← h6_obs]
  exact hR6 hist6 hhw6 h6_det0

private theorem opFaultMask_ibmCycle_false (sec : Sector) (c : Nat) :
    ∀ op ∈ ibmCycle ibmStandardSchedule c false, ∀ f, opFaultMask sec op f = 0 := by
  intro op hop f; unfold ibmCycle at hop
  simp only [ibmStandardSchedule, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hop
  rcases hop with (((((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | h15) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
  all_goals try (cases f <;> rfl)
  rcases h15 with ⟨t, ht_mem, ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
  rcases ht_mem with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_map] at ht <;>
    (rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases f <;> rfl)

private theorem opFaultMask_wf_lt144 {nDet : Nat} (sec : Sector) (op : Op) (hwf : op.wfR nDet) (f : PhysFault) :
    opFaultMask sec op f < 2 ^ 144 := by
  have h1shl : ∀ q < 144, (1 : Nat) <<< q < 2 ^ 144 := fun q hq => by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hq
  cases op with
  | cnot ctrl tgt noisy =>
    rcases hwf with ⟨h1, h2, _⟩
    cases noisy <;> cases f <;> simp only [opFaultMask]
    all_goals try exact Nat.pow_pos (by omega)
    apply Nat.xor_lt_two_pow
    · rename_i p1 _; cases p1.sectorBit sec; exact Nat.pow_pos (by omega); exact h1shl ctrl h1
    · rename_i _ p2; cases p2.sectorBit sec; exact Nat.pow_pos (by omega); exact h1shl tgt h2
  | idle q noisy =>
    cases noisy <;> cases f <;> simp only [opFaultMask]
    all_goals try exact Nat.pow_pos (by omega)
    rename_i p; cases p.sectorBit sec; exact Nat.pow_pos (by omega); exact h1shl q hwf
  | prepX j noisy =>
    simp only [Op.wfR] at hwf
    cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
    all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (xAncWire j) (by simp [xAncWire]; omega); exact Nat.pow_pos (by omega))
  | measX j _ noisy =>
    simp only [Op.wfR] at hwf
    cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
    all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (xAncWire j) (by simp [xAncWire]; omega); exact Nat.pow_pos (by omega))
  | prepZ j noisy =>
    simp only [Op.wfR] at hwf
    cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
    all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (zAncWire j) (by simp [zAncWire]; omega); exact Nat.pow_pos (by omega))
  | measZ j _ noisy =>
    simp only [Op.wfR] at hwf
    cases noisy <;> cases f <;> cases sec <;> simp only [opFaultMask]
    all_goals first | exact Nat.pow_pos (by omega) | (split; exact h1shl (zAncWire j) (by simp [zAncWire]; omega); exact Nat.pow_pos (by omega))

private theorem localFault_wf_of_checkStencilSig (sec : Sector) (keys : Vec180 Nat) (kt : KeyTrie)
    (c k : Nat) (f : PhysFault) (st rec : Nat)
    (hchk : checkStencilSig keys kt (packSigR 108 sec st rec) = true) :
    let detLoc := sparsifyDetR 108 rec
    let obsLoc := sectorObs sec st
    let r2Loc := (rec >>> 72) &&& ((1 <<< 36) - 1)
    let stCyc := if (detLoc &&& ((1 <<< 36) - 1)) == 0 then c + 1 else c
    LocalFault.wf keys ⟨c, k, f, detLoc, obsLoc, r2Loc, stCyc⟩ := by
  have hpack_r0 := packSigR108_r0 sec st rec
  have hpack_r1 := packSigR108_r1 sec st rec
  have hpack_r2 := packSigR108_r2 sec st rec
  have hpack_obs := packSigR108_obs sec st rec
  unfold checkStencilSig at hchk
  dsimp only at hchk
  rw [hpack_r0, hpack_r1, hpack_r2, hpack_obs] at hchk
  have hchk' := Bool.and_eq_true _ _ |>.mp hchk
  have hlocal : (rec &&& ((1 <<< 36) - 1)) = 0 ∨
      (((rec >>> 72) &&& ((1 <<< 36) - 1)) ^^^ ((rec >>> 36) &&& ((1 <<< 36) - 1))) = 0 := by
    have hor := Bool.or_eq_true _ _ |>.mp hchk'.1
    exact hor.imp beq_iff_eq.mp beq_iff_eq.mp
  have hkey := hchk'.2
  have h1shl36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl108 : (1 : Nat) <<< 108 = 2 ^ 108 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hdet_lt108 : sparsifyDetR 108 rec < 2 ^ 108 := by
    unfold sparsifyDetR
    apply Nat.xor_lt_two_pow
    · rw [h1shl108, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
    · rw [h1shl108, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hd0_eq : (sparsifyDetR 108 rec &&& ((1 <<< 36) - 1)) = (rec &&& ((1 <<< 36) - 1)) := by
    unfold sparsifyDetR; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 36
    · have h1 : i < 108 := by omega
      have h2 : ¬ 36 ≤ i := by omega
      simp [hi, h1, h2]
    · simp [hi]
  have hd2_eq : ((sparsifyDetR 108 rec >>> 72) &&& ((1 <<< 36) - 1)) =
      (((rec >>> 72) &&& ((1 <<< 36) - 1)) ^^^ ((rec >>> 36) &&& ((1 <<< 36) - 1))) := by
    unfold sparsifyDetR; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft, h1shl36, h1shl108, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 36
    · have h1 : 72 + i < 108 := by omega
      have h2 : 36 ≤ 72 + i := by omega
      have h3 : 72 + i - 36 = 36 + i := by omega
      simp [hi, h1, h2, h3]
    · simp [hi]
  have hr2_lt36 : ((rec >>> 72) &&& ((1 <<< 36) - 1)) < 2 ^ 36 := by
    rw [h1shl36, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hobs_lt12 : sectorObs sec st < 2 ^ 12 := by
    apply lt_two_pow_of_testBit_false _ 12
    intro i hi; cases sec with
    | X => unfold sectorObs; rw [lzLogical_testBit]; simp [show ¬ i < 12 by omega]
    | Z => unfold sectorObs; rw [lxLogical_testBit]; simp [show ¬ i < 12 by omega]
  refine ⟨?_, ?_, hr2_lt36, hobs_lt12, ?_, ?_, ?_, ?_⟩
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega
  · intro i hi; dsimp only at hi ⊢
    rw [Nat.testBit_shiftLeft]
    split at hi
    · rename_i hd0z
      by_cases hle : 36 * c ≤ i
      · have hlt36 : i - 36 * c < 36 := by omega
        have h0 := congrArg (fun n => n.testBit (i - 36 * c)) (beq_iff_eq.mp hd0z)
        rw [Nat.testBit_and, h1shl36, Nat.testBit_two_pow_sub_one, decide_eq_true hlt36, Bool.and_true, Nat.zero_testBit] at h0
        rw [decide_eq_true hle, Bool.true_and, h0]
      · rw [decide_eq_false hle, Bool.false_and]
    · have hnot : ¬ 36 * c ≤ i := by omega
      rw [decide_eq_false hnot, Bool.false_and]
  · intro i hi; dsimp only at hi ⊢
    rw [Nat.testBit_shiftLeft]
    split at hi
    · have hge108 : 108 ≤ i - 36 * c := by omega
      have h0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdet_lt108 (Nat.pow_le_pow_right (by omega) hge108))
      rw [h0, Bool.and_false]
    · rename_i hd0nz
      have hd0_ne : (rec &&& ((1 <<< 36) - 1)) ≠ 0 := by
        rw [← hd0_eq]; exact fun h => hd0nz (beq_iff_eq.mpr h)
      have hd2_z : ((sparsifyDetR 108 rec >>> 72) &&& ((1 <<< 36) - 1)) = 0 := by
        rw [hd2_eq]; rcases hlocal with h0 | h2; exact absurd h0 hd0_ne; exact h2
      by_cases hle : 36 * c ≤ i
      · by_cases hlt108 : i - 36 * c < 108
        · have hj : i - 36 * c - 72 < 36 := by omega
          have h0 := congrArg (fun n => n.testBit (i - 36 * c - 72)) hd2_z
          rw [Nat.testBit_and, h1shl36, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true,
              Nat.testBit_shiftRight, Nat.zero_testBit] at h0
          have heq_sub : 72 + (i - 36 * c - 72) = i - 36 * c := by omega
          rw [heq_sub] at h0
          rw [decide_eq_true hle, Bool.true_and, h0]
        · have hge108 : 108 ≤ i - 36 * c := by omega
          have h0 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdet_lt108 (Nat.pow_le_pow_right (by omega) hge108))
          rw [decide_eq_true hle, Bool.true_and, h0]
      · rw [decide_eq_false hle, Bool.false_and]
  · intro N hN; dsimp only at hN ⊢
    exact foldSyn36_shifted_sparsify108 c rec N hN
  · dsimp only
    by_cases hc0 : (sectorObs sec st <<< 36 ^^^ ((rec >>> 72) &&& ((1 <<< 36) - 1))) = 0
    · exact Or.inl hc0
    · right
      have hbf : ((sectorObs sec st <<< 36 ^^^ ((rec >>> 72) &&& ((1 <<< 36) - 1))) == 0) = false :=
        beq_false_of_ne hc0
      rw [hbf] at hkey
      cases hlu : kt.lookup (sectorObs sec st <<< 36 ^^^ ((rec >>> 72) &&& ((1 <<< 36) - 1))) with
      | none => rw [hlu] at hkey; simp at hkey
      | some idx =>
        rw [hlu] at hkey
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkey
        exact ⟨idx, hkey.1, hkey.2⟩

/-- Master All-Rounds Persistence Theorem for a single sector `sec ∈ {X, Z}`:
    reduces ANY round count `R : Nat` and ANY `hist : List PhysFault` with `physWeight hist ≤ 5`
    to `checkOneCycleStencil`, `checkPairTrie`, and the certified `R = 6` completeness theorem! -/
private theorem all_rounds_sector_distance_ge_6 (sec : Sector)
    (keys : Vec180 Nat) (kt : KeyTrie) (pt : PairTrie)
    (hstencil : checkOneCycleStencil sec keys kt = true)
    (hpt : checkPairTrie keys pt = true)
    (hR6 : ∀ (hist6 : List PhysFault), physWeight hist6 ≤ 5 →
      let ops6 := ibmBB72Circuit ibmStandardSchedule
      let res6 := execFwd sec ops6 (List.zipWith (opFaultMask sec) ops6 hist6) 0 0
      sparsifyDet res6.2 = 0 →
      sectorObs sec res6.1 = 0)
    (R : Nat) (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72CircuitR R ibmStandardSchedule
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDetR (36 * (R + 2)) res.2 = 0 →
    sectorObs sec res.1 = 0 := by
  intro ops res hdet0
  let ms := List.zipWith (opFaultMask sec) ops hist
  have hms_filter_le : (ms.filter (fun m => m != 0)).length ≤ physWeight hist := by
    have hgo : ∀ (xs : List Op) (hs : List PhysFault),
        ((List.zipWith (opFaultMask sec) xs hs).filter (fun m => m != 0)).length ≤ physWeight hs := by
      intro xs; induction xs with
      | nil => intro hs; simp
      | cons x xs ih =>
        intro hs; cases hs with
        | nil => simp
        | cons f fs =>
          simp only [List.zipWith_cons_cons, List.filter_cons, physWeight]
          have hsub := ih fs; unfold physWeight at hsub
          cases hf : f.isActive
          · have hm0 : opFaultMask sec x f = 0 := by
              cases f with
              | none => cases x with | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n => cases n <;> cases sec <;> rfl
              | single p =>
                simp only [PhysFault.isActive, bne_eq_false_iff_eq] at hf; subst hf
                cases x with | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n => cases n <;> cases sec <;> rfl
              | pair p1 p2 =>
                simp only [PhysFault.isActive, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
                rcases hf with ⟨rfl, rfl⟩
                cases x with | cnot _ _ n | idle _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n =>
                  cases n <;> cases sec <;> simp [opFaultMask, Pauli.sectorBit, Pauli.xBit, Pauli.zBit]
            simp [hm0, hsub]
          · cases (opFaultMask sec x f != 0) <;> simp <;> omega
    exact hgo ops hist
  obtain ⟨entries, hent_len, hent_mem, hent_pw, hres1, hres2⟩ := execFwd_single_decomp sec ops ms
  have hent_le5 : entries.length ≤ 5 := Nat.le_trans hent_len (Nat.le_trans hms_filter_le hw)
  have hops_len := ibmBB72CircuitR_std_length
  have hops_getD := ibmBB72CircuitR_std_getD
  have hmask_cyc0 := opFaultMask_ibmCycle_std_cyc0 sec
  -- Every entry `(idx, m)` in `entries` has `idx < 720 * R`, `m < 2^144`, and exact `fault` in `hist`
  have hent_props : ∀ e ∈ entries, e.1 < 720 * R ∧ e.2 < 2 ^ 144 ∧
      e.2 = opFaultMask sec ((ibmCycle ibmStandardSchedule 0 true).getD (e.1 % 720) (Op.idle 0 false))
              (hist.getD e.1 PhysFault.none) := by
    intro e he
    obtain ⟨hlt_ops, hne0, hget_ms⟩ := hent_mem e he
    have hlen_ops := hops_len R
    have hlt_tot : e.1 < 720 * (R + 2) := hlen_ops ▸ hlt_ops
    have hc_tot : e.1 / 720 < R + 2 := by omega
    have hk : e.1 % 720 < 720 := Nat.mod_lt e.1 (by omega)
    have hzip_get : ∀ (xs : List Op) (hs : List PhysFault) (i : Nat), i < xs.length →
        (List.zipWith (opFaultMask sec) xs hs).getD i 0 =
        if i < hs.length then opFaultMask sec (xs.getD i (Op.idle 0 false)) (hs.getD i PhysFault.none) else 0 := by
      intro xs; induction xs with
      | nil => intro _ _ hi; simp at hi
      | cons x xs ih =>
        intro hs i hi
        cases hs with
        | nil => simp [List.getD]
        | cons h hs =>
          cases i with
          | zero => simp [List.getD]
          | succ i =>
            simp only [List.zipWith_cons_cons, List.getD, List.getElem?_cons_succ, List.length_cons,
              Nat.succ_lt_succ_iff]
            exact ih hs i (Nat.lt_of_succ_lt_succ hi)
    have hms_e := hzip_get ops hist e.1 hlt_ops
    rw [hget_ms] at hms_e
    have hlt_hist : e.1 < hist.length := by
      apply Classical.byContradiction; intro hge; simp [hge] at hms_e; exact hne0 hms_e
    simp only [hlt_hist, ↓reduceIte] at hms_e
    have hidx_eq : e.1 = 720 * (e.1 / 720) + e.1 % 720 := by omega
    have hop_eq := hops_getD R (e.1 / 720) (e.1 % 720) hc_tot hk
    rw [← hidx_eq] at hop_eq
    rw [hop_eq] at hms_e
    have hc_ltR : e.1 / 720 < R := by
      apply Classical.byContradiction; intro hge
      have hdec : decide (e.1 / 720 < R) = false := decide_eq_false hge
      rw [hdec] at hms_e
      have hmem_op : (ibmCycle ibmStandardSchedule (e.1 / 720) false).getD (e.1 % 720) (Op.idle 0 false) ∈
          ibmCycle ibmStandardSchedule (e.1 / 720) false := by
        have hl : e.1 % 720 < (ibmCycle ibmStandardSchedule (e.1 / 720) false).length := by rw [ibmCycle_std_length]; exact hk
        simp only [List.getD, List.getElem?_eq_getElem hl, Option.getD_some]
        exact List.getElem_mem hl
      -- All ops in noiseless `ibmCycle _ false` have `opFaultMask = 0`!
      have h0 : opFaultMask sec ((ibmCycle ibmStandardSchedule (e.1 / 720) false).getD (e.1 % 720) (Op.idle 0 false))
          (hist.getD e.1 PhysFault.none) = 0 :=
        opFaultMask_ibmCycle_false sec (e.1 / 720) _ hmem_op _
      rw [h0] at hms_e; exact hne0 hms_e
    have hdec_t : decide (e.1 / 720 < R) = true := decide_eq_true hc_ltR
    rw [hdec_t, hmask_cyc0 (e.1 / 720) (e.1 % 720) _ hk] at hms_e
    have hm_lt144 : e.2 < 2 ^ 144 := by
      rw [hms_e]
      have hl0 : e.1 % 720 < (ibmCycle ibmStandardSchedule 0 true).length := by rw [ibmCycle_std_length]; exact hk
      have hop0_mem : (ibmCycle ibmStandardSchedule 0 true).getD (e.1 % 720) (Op.idle 0 false) ∈
          ibmCycle ibmStandardSchedule 0 true := by
        simp only [List.getD, List.getElem?_eq_getElem hl0, Option.getD_some]; exact List.getElem_mem hl0
      exact opFaultMask_wf_lt144 sec _ (ibmCycle_std_wf 0 true 36 (Nat.le_refl _) _ hop0_mem) _
    exact ⟨by omega, hm_lt144, hms_e⟩
  -- Build `fs : List LocalFault` from `entries`
  let mkLocal (e : Nat × Nat) : LocalFault :=
    let c := e.1 / 720
    let k := e.1 % 720
    let f := hist.getD e.1 PhysFault.none
    let res1 := execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt k e.2) 0 0
    let detLoc := sparsifyDetR 108 res1.2
    let obsLoc := sectorObs sec res1.1
    let r2Loc := (res1.2 >>> 72) &&& ((1 <<< 36) - 1)
    let stCyc := if (detLoc &&& ((1 <<< 36) - 1)) == 0 then c + 1 else c
    ⟨c, k, f, detLoc, obsLoc, r2Loc, stCyc⟩
  let fs := entries.map mkLocal
  have hfs_len : fs.length ≤ 5 := by simp [fs, hent_le5]
  -- Verify `hdet0` and `obs` in terms of `fs`!
  have hfs_det0 : xorList (fs.map fun a => a.detLocal <<< (36 * a.cyc)) = 0 := by
    dsimp only [res, ops, ms] at hdet0
    rw [hres2, sparsifyDetR_xorList, List.map_map] at hdet0
    rw [← hdet0]; dsimp only [fs]; rw [List.map_map]; apply congrArg xorList
    apply List.map_congr_left; intro e he
    obtain ⟨hltR, hm144, _⟩ := hent_props e he
    have hsf := singleFault_allRounds_eval R sec (e.1 / 720) (e.1 % 720) e.2 (by omega) (Nat.mod_lt _ (by omega)) hm144
    have hidx : 720 * (e.1 / 720) + e.1 % 720 = e.1 := by omega
    rw [hidx] at hsf
    exact hsf.2.symm
  have hfs_obs : sectorObs sec res.1 =
      xorList (fs.map LocalFault.obsLocal) := by
    dsimp only [res, ops, ms]
    rw [hres1, obsFn_xorList, List.map_map]
    dsimp only [fs]; rw [List.map_map]; apply congrArg xorList
    apply List.map_congr_left; intro e he
    obtain ⟨hltR, hm144, _⟩ := hent_props e he
    have hsf := singleFault_allRounds_eval R sec (e.1 / 720) (e.1 % 720) e.2 (by omega) (Nat.mod_lt _ (by omega)) hm144
    have hidx : 720 * (e.1 / 720) + e.1 % 720 = e.1 := by omega
    rw [hidx] at hsf
    dsimp only [Function.comp_def, mkLocal]
    rw [sectorObs_mask72 sec, hsf.1, ← sectorObs_mask72 sec]
  -- Verify `a.wf keys ∧ a.cyc + 3 ≤ R + 2` for every `a ∈ fs` using `hstencil`!
  have hfs_wf : ∀ a ∈ fs, a.wf keys ∧ a.cyc + 3 ≤ R + 2 := by
    intro a ha
    simp only [fs, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩
    obtain ⟨hltR, hm144, hm_eq⟩ := hent_props e he
    have hk : e.1 % 720 < 720 := Nat.mod_lt _ (by omega)
    have h1_wf := ibmBB72CircuitR_std_wf 1
    have h1_len : (ibmBB72CircuitR 1 ibmStandardSchedule).length = 2160 := by
      have := hops_len 1; omega
    have hop1_eq : (ibmBB72CircuitR 1 ibmStandardSchedule).getD (e.1 % 720) (Op.idle 0 false) =
        (ibmCycle ibmStandardSchedule 0 true).getD (e.1 % 720) (Op.idle 0 false) := by
      have h := hops_getD 1 0 (e.1 % 720) (by omega) hk
      simpa using h
    have hst_ex := bwdCheckStencilRev_extract sec keys kt (ibmBB72CircuitR 1 ibmStandardSchedule) h1_wf
      (initSensR 108 sec) hstencil (e.1 % 720) (hist.getD e.1 PhysFault.none) (by omega)
    dsimp only at hst_ex
    rw [hop1_eq, ← hm_eq] at hst_ex
    have hchk : checkStencilSig keys kt (evalSens (initSensR 108 sec)
        (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).1 ^^^
        (execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0).2) = true := by
      rcases hst_ex with hm0 | hok
      · exact absurd hm0 (hent_mem e he).2.1
      · exact hok
    let res1 := execFwd sec (ibmBB72CircuitR 1 ibmStandardSchedule) (singleMaskAt (e.1 % 720) e.2) 0 0
    have hrec1_lt : res1.2 < 2 ^ 108 :=
      execFwd_rec_ltR 108 sec _ h1_wf _ 0 0 (Nat.pow_pos (by omega))
    rw [evalSens_initSensR_eq_packSigR 108 sec res1.1 res1.2 hrec1_lt] at hchk
    exact ⟨localFault_wf_of_checkStencilSig sec keys kt (e.1 / 720) (e.1 % 720) (hist.getD e.1 PhysFault.none) res1.1 res1.2 hchk,
           by dsimp only [mkLocal]; omega⟩
  -- Apply the pure combinatorial engine!
  rw [hfs_obs]
  rcases allRounds_cluster_or_zero keys pt hpt (R + 2) fs hfs_len hfs_wf hfs_det0 with hzero | ⟨cMin, hwin⟩
  · exact hzero
  · dsimp only [fs] at hfs_det0 ⊢
    rw [List.map_map] at hfs_det0 ⊢
    exact embed_window6_obs_zero sec hR6 hist entries cMin hent_le5 hent_pw
      (fun e he => ⟨(hent_props e he).2.1, (hent_props e he).2.2⟩)
      (fun e he => hwin (mkLocal e) (List.mem_map_of_mem (f := mkLocal) he))
      hfs_det0

/-! ### 4. Headline All-Rounds Persistence Theorems (`∀ R : Nat`) -/

/-- **All-Rounds Persistence Theorem (X-error sector / Z-memory, `∀ R : Nat`):**
    For EVERY round count `R : Nat` and EVERY physical fault history `hist : List PhysFault`
    of weight `≤ 5` on IBM's pinned `fa77e33` BB72 circuit (`ibmBB72CircuitR R ibmStandardSchedule`),
    if all `36 * (R + 2)` sparsified detectors vanish, then all 12 logical Z observables vanish! -/
theorem bb72_X_sector_all_rounds_distance_ge_6 (R : Nat) (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72CircuitR R ibmStandardSchedule
    let res := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    sparsifyDetR (36 * (R + 2)) res.2 = 0 → lzLogical res.1 = 0 :=
  all_rounds_sector_distance_ge_6 Sector.X SectorX.keys SectorX.keyTrie SectorX.pairTrie
    stencil_X_ok SectorX.pairTrie_complete SectorX.bb72_X_sector_distance_ge_6 R hist hw

/-- **All-Rounds Persistence Theorem (Z-error sector / X-memory, `∀ R : Nat`):**
    For EVERY round count `R : Nat` and EVERY physical fault history `hist : List PhysFault`
    of weight `≤ 5` on IBM's pinned `fa77e33` BB72 circuit (`ibmBB72CircuitR R ibmStandardSchedule`),
    if all `36 * (R + 2)` sparsified detectors vanish, then all 12 logical X observables vanish! -/
theorem bb72_Z_sector_all_rounds_distance_ge_6 (R : Nat) (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72CircuitR R ibmStandardSchedule
    let res := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    sparsifyDetR (36 * (R + 2)) res.2 = 0 → lxLogical res.1 = 0 :=
  all_rounds_sector_distance_ge_6 Sector.Z SectorZ.keys SectorZ.keyTrie SectorZ.pairTrie
    stencil_Z_ok SectorZ.pairTrie_complete SectorZ.bb72_Z_sector_distance_ge_6 R hist hw

/-- **Combined All-Rounds Stabilizer-Membership Theorem (`∀ R : Nat`):**
    For EVERY round count `R : Nat` and EVERY physical fault history `hist : List PhysFault`
    of weight `≤ 5` on IBM's pinned `fa77e33` BB72 circuit:
    - In the Z-memory (X-error) sector, every silent error lies strictly in the X-stabilizer group
      `InRowSpan hxIndepRows`!
    - In the X-memory (Z-error) sector, every silent error lies strictly in the Z-stabilizer group
      `InRowSpan hzIndepRows`! -/
theorem bb72_all_rounds_silent_is_stabilizer (R : Nat) (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72CircuitR R ibmStandardSchedule
    let resX := execFwd Sector.X ops (List.zipWith (opFaultMask Sector.X) ops hist) 0 0
    let resZ := execFwd Sector.Z ops (List.zipWith (opFaultMask Sector.Z) ops hist) 0 0
    (sparsifyDetR (36 * (R + 2)) resX.2 = 0 → InRowSpan hxIndepRows (resX.1 &&& ((1 <<< 72) - 1))) ∧
    (sparsifyDetR (36 * (R + 2)) resZ.2 = 0 → InRowSpan hzIndepRows (resZ.1 &&& ((1 <<< 72) - 1))) := by
  have hlt72 : ∀ x : Nat, (x &&& ((1 <<< 72) - 1)) < 2 ^ 72 := fun x => by
    have h1shl : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [h1shl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt x (Nat.pow_pos (by omega))
  have hhz0 : hzSyndrome 0 = 0 := by decide +kernel
  have hhx0 : hxSyndrome 0 = 0 := by decide +kernel
  have hhz_xor : ∀ a b, hzSyndrome (a ^^^ b) = hzSyndrome a ^^^ hzSyndrome b := fun a b => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, hzSyndrome_testBit, hzSyndrome_testBit, hzSyndrome_testBit, dotGF2_xor_right]
    by_cases hi : i < 36 <;> simp [hi]
  have hhx_xor : ∀ a b, hxSyndrome (a ^^^ b) = hxSyndrome a ^^^ hxSyndrome b := fun a b => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, hxSyndrome_testBit, hxSyndrome_testBit, hxSyndrome_testBit, dotGF2_xor_right]
    by_cases hi : i < 36 <;> simp [hi]
  constructor
  · intro hdet
    have hlz := bb72_X_sector_all_rounds_distance_ge_6 R hist hw hdet
    have hlz' : lzLogical ((execFwd Sector.X (ibmBB72CircuitR R ibmStandardSchedule)
        (List.zipWith (opFaultMask Sector.X) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) = 0 := by
      rw [← lzLogical_mask72]; exact hlz
    have hsyn := tail_cycle_silent_zero_syndrome R Sector.X ibmStandardSchedule
      (ibmBB72CircuitR_std_pre_wf R) (ibmBB72CircuitR_std_wf R) tailBasis_X_ok
      hzSyndrome rfl hhz0 hhz_xor hist hdet
    exact hzSyndrome_zero_lzLogical_zero_in_hxRowSpan _ (hlt72 _) hsyn hlz'
  · intro hdet
    have hlx := bb72_Z_sector_all_rounds_distance_ge_6 R hist hw hdet
    have hlx' : lxLogical ((execFwd Sector.Z (ibmBB72CircuitR R ibmStandardSchedule)
        (List.zipWith (opFaultMask Sector.Z) (ibmBB72CircuitR R ibmStandardSchedule) hist) 0 0).1 &&& ((1 <<< 72) - 1)) = 0 := by
      rw [← lxLogical_mask72]; exact hlx
    have hsyn := tail_cycle_silent_zero_syndrome R Sector.Z ibmStandardSchedule
      (ibmBB72CircuitR_std_pre_wf R) (ibmBB72CircuitR_std_wf R) tailBasis_Z_ok
      hxSyndrome rfl hhx0 hhx_xor hist hdet
    exact hxSyndrome_zero_lxLogical_zero_in_hzRowSpan _ (hlt72 _) hsyn hlx'

end BB72CircuitDistance
