/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Straight-line CSS circuit DSL, forward Pauli-frame semantics, GF(2) XOR
linearity, full 15-Pauli CNOT / 3-Pauli idle joint-to-CSS projection,
backward sensitivity propagator with proved Forward = Backward adjoint
equivalence, sparsified-detector equivalence, and exact instantiation of
IBM's pinned sbravyi/BivariateBicycleCodes@fa77e33 6-round BB72 schedule
(plus the valid distance-3 comparison schedule).
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code

namespace BB72CircuitDistance

/-! ### Fast O(1) 144-entry kernel-friendly vector (`Vec16` and `Vec144`) -/

structure Vec16 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α
  v12 : α
  v13 : α
  v14 : α
  v15 : α

def Vec16.replicate {α : Type} (x : α) : Vec16 α :=
  ⟨x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x⟩

def Vec16.get {α : Type} (v : Vec16 α) (i : Nat) : α :=
  match i with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | 7 => v.v7
  | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11
  | 12 => v.v12 | 13 => v.v13 | 14 => v.v14 | _ => v.v15

theorem Vec16.get_replicate {α : Type} (x : α) (i : Nat) :
    (Vec16.replicate x).get i = x := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | _ + 15 => rfl

def Vec16.set {α : Type} (v : Vec16 α) (i : Nat) (x : α) : Vec16 α :=
  match i with
  | 0 => { v with v0 := x } | 1 => { v with v1 := x }
  | 2 => { v with v2 := x } | 3 => { v with v3 := x }
  | 4 => { v with v4 := x } | 5 => { v with v5 := x }
  | 6 => { v with v6 := x } | 7 => { v with v7 := x }
  | 8 => { v with v8 := x } | 9 => { v with v9 := x }
  | 10 => { v with v10 := x } | 11 => { v with v11 := x }
  | 12 => { v with v12 := x } | 13 => { v with v13 := x }
  | 14 => { v with v14 := x } | _ => { v with v15 := x }

theorem Vec16.get_set {α : Type} (v : Vec16 α) (i j : Nat) (x : α)
    (hi : i < 16) (hj : j < 16) :
    (v.set i x).get j = if j == i then x else v.get j := by
  have : ∀ (k : Fin 16) (l : Fin 16),
      (v.set k.val x).get l.val = if l.val == k.val then x else v.get l.val := by
    intro ⟨k, hk⟩ ⟨l, hl⟩
    match k, l with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
    | 0, 8 | 0, 9 | 0, 10 | 0, 11 | 0, 12 | 0, 13 | 0, 14 | 0, 15
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
    | 1, 8 | 1, 9 | 1, 10 | 1, 11 | 1, 12 | 1, 13 | 1, 14 | 1, 15
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
    | 2, 8 | 2, 9 | 2, 10 | 2, 11 | 2, 12 | 2, 13 | 2, 14 | 2, 15
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7
    | 3, 8 | 3, 9 | 3, 10 | 3, 11 | 3, 12 | 3, 13 | 3, 14 | 3, 15
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7
    | 4, 8 | 4, 9 | 4, 10 | 4, 11 | 4, 12 | 4, 13 | 4, 14 | 4, 15
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7
    | 5, 8 | 5, 9 | 5, 10 | 5, 11 | 5, 12 | 5, 13 | 5, 14 | 5, 15
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7
    | 6, 8 | 6, 9 | 6, 10 | 6, 11 | 6, 12 | 6, 13 | 6, 14 | 6, 15
    | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7
    | 7, 8 | 7, 9 | 7, 10 | 7, 11 | 7, 12 | 7, 13 | 7, 14 | 7, 15
    | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7
    | 8, 8 | 8, 9 | 8, 10 | 8, 11 | 8, 12 | 8, 13 | 8, 14 | 8, 15
    | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7
    | 9, 8 | 9, 9 | 9, 10 | 9, 11 | 9, 12 | 9, 13 | 9, 14 | 9, 15
    | 10, 0 | 10, 1 | 10, 2 | 10, 3 | 10, 4 | 10, 5 | 10, 6 | 10, 7
    | 10, 8 | 10, 9 | 10, 10 | 10, 11 | 10, 12 | 10, 13 | 10, 14 | 10, 15
    | 11, 0 | 11, 1 | 11, 2 | 11, 3 | 11, 4 | 11, 5 | 11, 6 | 11, 7
    | 11, 8 | 11, 9 | 11, 10 | 11, 11 | 11, 12 | 11, 13 | 11, 14 | 11, 15
    | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 | 12, 5 | 12, 6 | 12, 7
    | 12, 8 | 12, 9 | 12, 10 | 12, 11 | 12, 12 | 12, 13 | 12, 14 | 12, 15
    | 13, 0 | 13, 1 | 13, 2 | 13, 3 | 13, 4 | 13, 5 | 13, 6 | 13, 7
    | 13, 8 | 13, 9 | 13, 10 | 13, 11 | 13, 12 | 13, 13 | 13, 14 | 13, 15
    | 14, 0 | 14, 1 | 14, 2 | 14, 3 | 14, 4 | 14, 5 | 14, 6 | 14, 7
    | 14, 8 | 14, 9 | 14, 10 | 14, 11 | 14, 12 | 14, 13 | 14, 14 | 14, 15
    | 15, 0 | 15, 1 | 15, 2 | 15, 3 | 15, 4 | 15, 5 | 15, 6 | 15, 7
    | 15, 8 | 15, 9 | 15, 10 | 15, 11 | 15, 12 | 15, 13 | 15, 14 | 15, 15 => rfl
    | _ + 16, _ | _, _ + 16 => omega
  exact this ⟨i, hi⟩ ⟨j, hj⟩

structure Vec144 (α : Type) where
  b0 : Vec16 α
  b1 : Vec16 α
  b2 : Vec16 α
  b3 : Vec16 α
  b4 : Vec16 α
  b5 : Vec16 α
  b6 : Vec16 α
  b7 : Vec16 α
  b8 : Vec16 α

def Vec144.replicate {α : Type} (x : α) : Vec144 α :=
  let b := Vec16.replicate x
  ⟨b, b, b, b, b, b, b, b, b⟩

def Vec144.get {α : Type} (v : Vec144 α) (q : Nat) : α :=
  let hi := q >>> 4
  let lo := q &&& 15
  match hi with
  | 0 => v.b0.get lo | 1 => v.b1.get lo | 2 => v.b2.get lo
  | 3 => v.b3.get lo | 4 => v.b4.get lo | 5 => v.b5.get lo
  | 6 => v.b6.get lo | 7 => v.b7.get lo | _ => v.b8.get lo

theorem Vec144.get_replicate {α : Type} (x : α) (q : Nat) :
    (Vec144.replicate x).get q = x := by
  unfold Vec144.get Vec144.replicate
  dsimp only
  match q >>> 4 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => exact Vec16.get_replicate x (q &&& 15)

def Vec144.set {α : Type} (v : Vec144 α) (q : Nat) (x : α) : Vec144 α :=
  let hi := q >>> 4
  let lo := q &&& 15
  match hi with
  | 0 => { v with b0 := v.b0.set lo x }
  | 1 => { v with b1 := v.b1.set lo x }
  | 2 => { v with b2 := v.b2.set lo x }
  | 3 => { v with b3 := v.b3.set lo x }
  | 4 => { v with b4 := v.b4.set lo x }
  | 5 => { v with b5 := v.b5.set lo x }
  | 6 => { v with b6 := v.b6.set lo x }
  | 7 => { v with b7 := v.b7.set lo x }
  | _ => { v with b8 := v.b8.set lo x }

private theorem hi_lo_eq {p q : Nat} (hp : p < 144) (hq : q < 144)
    (hhi : p >>> 4 = q >>> 4) (hlo : p &&& 15 = q &&& 15) : p = q := by
  have hp1 : p >>> 4 = p / 16 := Nat.shiftRight_eq_div_pow p 4
  have hq1 : q >>> 4 = q / 16 := Nat.shiftRight_eq_div_pow q 4
  have hp2 : p &&& 15 = p % 16 := Nat.and_two_pow_sub_one_eq_mod p 4
  have hq2 : q &&& 15 = q % 16 := Nat.and_two_pow_sub_one_eq_mod q 4
  omega

theorem Vec144.get_set {α : Type} (v : Vec144 α) (p q : Nat) (x : α)
    (hp : p < 144) (hq : q < 144) :
    (v.set p x).get q = if q == p then x else v.get q := by
  have hp_hi : p >>> 4 < 9 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hq_hi : q >>> 4 < 9 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hp_lo : p &&& 15 < 16 := by
    have : p &&& 15 = p % 16 := Nat.and_two_pow_sub_one_eq_mod p 4
    omega
  have hq_lo : q &&& 15 < 16 := by
    have : q &&& 15 = q % 16 := Nat.and_two_pow_sub_one_eq_mod q 4
    omega
  unfold Vec144.get Vec144.set
  by_cases hhi : q >>> 4 = p >>> 4
  · have hcase : ∀ (k : Fin 9), p >>> 4 = k.val →
        (v.set p x).get q = if q == p then x else v.get q := by
      intro ⟨k, hk⟩ hpk
      have hqk : q >>> 4 = k := hhi.trans hpk
      unfold Vec144.get Vec144.set
      rw [hpk, hqk]
      have hsub : (q &&& 15 == p &&& 15) = (q == p) := by
        cases h1 : (q &&& 15 == p &&& 15)
        · cases h2 : (q == p)
          · rfl
          · have heq := beq_iff_eq.mp h2; subst heq; simp at h1
        · have heq := hi_lo_eq hq hp hhi (beq_iff_eq.mp h1)
          subst heq; simp
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
        simp only [Vec16.get_set _ _ _ _ hp_lo hq_lo, hsub]
    exact hcase ⟨p >>> 4, hp_hi⟩ rfl
  · have hne : (q == p) = false := by
      cases h2 : (q == p)
      · rfl
      · have heq := beq_iff_eq.mp h2; subst heq; exact absurd rfl hhi
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hcase : ∀ (kp kq : Fin 9), p >>> 4 = kp.val → q >>> 4 = kq.val → kp.val ≠ kq.val →
        (v.set p x).get q = v.get q := by
      intro ⟨kp, hkp⟩ ⟨kq, hkq⟩ hpk hqk hneq
      unfold Vec144.get Vec144.set
      rw [hpk, hqk]
      match kp, kq with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 =>
        exact absurd rfl hneq
      | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8
      | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8
      | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8
      | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8
      | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8
      | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8
      | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 => rfl
    exact hcase ⟨p >>> 4, hp_hi⟩ ⟨q >>> 4, hq_hi⟩ rfl rfl (fun h => hhi h.symm)

/-! ### Physical Pauli Model & CSS Sector Projection -/

/-- Single-qubit Pauli error modulo phase. -/
inductive Pauli where
  | I | X | Z | Y
  deriving DecidableEq, Repr

/-- X-component of a single-qubit Pauli (`X` and `Y` contribute to the X-error sector). -/
def Pauli.xBit : Pauli → Bool
  | .I | .Z => false
  | .X | .Y => true

/-- Z-component of a single-qubit Pauli (`Z` and `Y` contribute to the Z-error sector). -/
def Pauli.zBit : Pauli → Bool
  | .I | .X => false
  | .Z | .Y => true

/-- CSS error sector: `X` errors are detected by Z-checks and flip `L_Z`;
    `Z` errors are detected by X-checks and flip `L_X`. -/
inductive Sector where
  | X | Z
  deriving DecidableEq, Repr

def Pauli.sectorBit : Sector → Pauli → Bool
  | .X, p => p.xBit
  | .Z, p => p.zBit

/-- Physical fault injection at a single circuit location (unit cost = 1). -/
inductive PhysFault where
  | none
  | single (p : Pauli)
  | pair (p1 p2 : Pauli)
  deriving DecidableEq, Repr

/-- Whether a physical fault is non-trivial (costs 1 physical location). -/
def PhysFault.isActive : PhysFault → Bool
  | .none => false
  | .single p => p != .I
  | .pair p1 p2 => (p1 != .I) || (p2 != .I)

/-! ### Straight-Line CSS Circuit DSL -/

/-- Qubit layout on 144 wires:
    - `0..71`:   data qubits (`data_left` 0..35, `data_right` 36..71)
    - `72..107`: Z-check ancillas (`Zcheck` 0..35)
    - `108..143`: X-check ancillas (`Xcheck` 0..35) -/
def dataWire (q : Nat) : Nat := q
def zAncWire (j : Nat) : Nat := 72 + j
def xAncWire (j : Nat) : Nat := 108 + j

/-- Elementary operations in a straight-line CSS syndrome-extraction circuit.
    `noisy` marks whether this operation is a physical fault location (true for
    the 6 noisy cycles, false for the 2 noiseless tail cycles). -/
inductive Op where
  | cnot (ctrl tgt : Nat) (noisy : Bool)
  | prepX (j : Nat) (noisy : Bool)
  | prepZ (j : Nat) (noisy : Bool)
  | measX (j : Nat) (bit : Nat) (noisy : Bool)
  | measZ (j : Nat) (bit : Nat) (noisy : Bool)
  | idle (q : Nat) (noisy : Bool)
  deriving DecidableEq, Repr

/-- Sector-projected fault mask (144-bit Nat) injected by a physical fault `f`
    at operation `op` in CSS sector `sec`.
    Matches `sbravyi/BivariateBicycleCodes@fa77e33/decoder_setup.py` lines 304-374:
    - `cnot ctrl tgt` (noisy): any of the 15 two-qubit Paulis `(p1, p2)` projects to
      `{ctrl}`, `{tgt}`, `{ctrl, tgt}`, or `∅` in each sector.
    - `idle q` (noisy): any of `{X, Y, Z}` projects to `{q}` or `∅`.
    - `prepX j` / `measX j` (noisy): `Z` flip projects to `{xAncWire j}` in Z-sector, `∅` in X-sector.
    - `prepZ j` / `measZ j` (noisy): `X` flip projects to `{zAncWire j}` in X-sector, `∅` in Z-sector.
    - noiseless operations admit only `0` (no fault). -/
def opFaultMask (sec : Sector) (op : Op) (f : PhysFault) : Nat :=
  match op, f with
  | .cnot ctrl tgt true, .pair p1 p2 =>
    (if p1.sectorBit sec then (1 <<< ctrl) else 0) ^^^
    (if p2.sectorBit sec then (1 <<< tgt) else 0)
  | .idle q true, .single p =>
    if p.sectorBit sec then (1 <<< q) else 0
  | .prepX j true, .single p =>
    match sec with
    | .Z => if p.zBit then (1 <<< xAncWire j) else 0
    | .X => 0
  | .measX j _ true, .single p =>
    match sec with
    | .Z => if p.zBit then (1 <<< xAncWire j) else 0
    | .X => 0
  | .prepZ j true, .single p =>
    match sec with
    | .X => if p.xBit then (1 <<< zAncWire j) else 0
    | .Z => 0
  | .measZ j _ true, .single p =>
    match sec with
    | .X => if p.xBit then (1 <<< zAncWire j) else 0
    | .Z => 0
  | _, _ => 0

/-- Whether a fault is injected BEFORE the operation (measurement readout flip)
    versus AFTER the operation (CNOT, Prep, Idle). -/
def opFaultBefore : Op → Bool
  | .measX _ _ _ | .measZ _ _ _ => true
  | _ => false

/-- Ideal 1-op forward propagation of a 144-bit Pauli frame `st` and 288-bit
    measurement record `rec` in CSS sector `sec`. -/
def stepOp (sec : Sector) (op : Op) (st rec : Nat) : Nat × Nat :=
  match op with
  | .cnot ctrl tgt _ =>
    match sec with
    | .X =>
      let st' := if st.testBit ctrl then st ^^^ (1 <<< tgt) else st
      (st', rec)
    | .Z =>
      let st' := if st.testBit tgt then st ^^^ (1 <<< ctrl) else st
      (st', rec)
  | .prepX j _ =>
    -- Resetting X-ancilla to |+⟩ clears both X and Z relative frames on that wire
    let q := xAncWire j
    let st' := if st.testBit q then st ^^^ (1 <<< q) else st
    (st', rec)
  | .prepZ j _ =>
    -- Resetting Z-ancilla to |0⟩ clears both X and Z relative frames on that wire
    let q := zAncWire j
    let st' := if st.testBit q then st ^^^ (1 <<< q) else st
    (st', rec)
  | .measX j bit _ =>
    match sec with
    | .Z =>
      let rec' := if st.testBit (xAncWire j) then rec ^^^ (1 <<< bit) else rec
      (st, rec')
    | .X => (st, rec)
  | .measZ j bit _ =>
    match sec with
    | .X =>
      let rec' := if st.testBit (zAncWire j) then rec ^^^ (1 <<< bit) else rec
      (st, rec')
    | .Z => (st, rec)
  | .idle _ _ => (st, rec)

/-- Single-step forward execution with an injected 144-bit sector fault mask `m`. -/
def stepWithMask (sec : Sector) (op : Op) (m : Nat) (st rec : Nat) : Nat × Nat :=
  if opFaultBefore op then
    stepOp sec op (st ^^^ m) rec
  else
    let (st', rec') := stepOp sec op st rec
    (st' ^^^ m, rec')

/-- Forward execution of a circuit `ops : List Op` with a per-step fault mask list `masks : List Nat`
    (missing tail entries default to `0`). Returns `(finalFrame, rawMeasBits)`. -/
def execFwd (sec : Sector) : List Op → List Nat → Nat → Nat → Nat × Nat
  | [], _, st, rec => (st, rec)
  | op :: ops, [], st, rec =>
    let (st', rec') := stepOp sec op st rec
    execFwd sec ops [] st' rec'
  | op :: ops, m :: ms, st, rec =>
    let (st', rec') := stepWithMask sec op m st rec
    execFwd sec ops ms st' rec'

/-- Pack the `(nDet + 12)`-bit signature of `(finalData, rawMeas)`:
    - bits `0 .. nDet - 37`:    temporal check record (all cycles before the final tail cycle)
    - bits `nDet - 36 .. nDet - 1`: final noiseless cycle syndrome (36 bits)
    - bits `nDet .. nDet + 11`: 12 logical observables (`L_Z` for X-sector, `L_X` for Z-sector). -/
def packSigR (nDet : Nat) (sec : Sector) (st rec : Nat) : Nat :=
  let obs := match sec with
    | .X => lzLogical st
    | .Z => lxLogical st
  (rec &&& ((1 <<< nDet) - 1)) ^^^ (obs <<< nDet)

/-- Default 6-round (8-cycle, 288-detector) packed signature. -/
abbrev packSig (sec : Sector) (st rec : Nat) : Nat := packSigR 288 sec st rec

/-- Full forward signature of a physical fault history `hist : List PhysFault`
    aligned with circuit `ops`. -/
def physHistorySig (sec : Sector) (ops : List Op) (hist : List PhysFault) : Nat :=
  let masks := List.zipWith (opFaultMask sec) ops hist
  let (st, rec) := execFwd sec ops masks 0 0
  packSig sec st rec

/-- Physical fault weight: number of active physical fault locations in `hist`. -/
def physWeight (hist : List PhysFault) : Nat :=
  (hist.filter PhysFault.isActive).length

/-! ### GF(2) Linearity of Forward Execution -/

private theorem stepOp_zero (sec : Sector) (op : Op) :
    stepOp sec op 0 0 = (0, 0) := by
  cases op <;> cases sec <;> simp [stepOp]

private theorem stepOp_xor (sec : Sector) (op : Op) (s1 r1 s2 r2 : Nat) :
    stepOp sec op (s1 ^^^ s2) (r1 ^^^ r2) =
    ((stepOp sec op s1 r1).1 ^^^ (stepOp sec op s2 r2).1,
     (stepOp sec op s1 r1).2 ^^^ (stepOp sec op s2 r2).2) := by
  cases op with
  | cnot ctrl tgt noisy =>
    cases sec <;> simp only [stepOp, Nat.testBit_xor] <;>
      cases s1.testBit _ <;> cases s2.testBit _ <;>
      simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  | prepX j noisy =>
    simp only [stepOp, Nat.testBit_xor]
    cases s1.testBit (xAncWire j) <;> cases s2.testBit (xAncWire j) <;>
      simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  | prepZ j noisy =>
    simp only [stepOp, Nat.testBit_xor]
    cases s1.testBit (zAncWire j) <;> cases s2.testBit (zAncWire j) <;>
      simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  | measX j bit noisy =>
    cases sec
    · simp [stepOp]
    · simp only [stepOp, Nat.testBit_xor]
      cases s1.testBit (xAncWire j) <;> cases s2.testBit (xAncWire j) <;>
        simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  | measZ j bit noisy =>
    cases sec
    · simp only [stepOp, Nat.testBit_xor]
      cases s1.testBit (zAncWire j) <;> cases s2.testBit (zAncWire j) <;>
        simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
    · simp [stepOp]
  | idle q noisy => simp [stepOp]

private theorem stepWithMask_xor (sec : Sector) (op : Op) (m1 m2 s1 r1 s2 r2 : Nat) :
    stepWithMask sec op (m1 ^^^ m2) (s1 ^^^ s2) (r1 ^^^ r2) =
    ((stepWithMask sec op m1 s1 r1).1 ^^^ (stepWithMask sec op m2 s2 r2).1,
     (stepWithMask sec op m1 s1 r1).2 ^^^ (stepWithMask sec op m2 s2 r2).2) := by
  unfold stepWithMask
  cases opFaultBefore op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stepOp_xor]
    simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  · simp only [↓reduceIte]
    have h : s1 ^^^ s2 ^^^ (m1 ^^^ m2) = (s1 ^^^ m1) ^^^ (s2 ^^^ m2) := by
      simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
    rw [h, stepOp_xor]

/-- Pointwise XOR of two mask lists (padding the shorter with 0). -/
def xorMasks : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ^^^ y) :: xorMasks xs ys

private theorem xorMasks_nil_right (ms : List Nat) : xorMasks ms [] = ms := by
  cases ms <;> rfl

theorem execFwd_zero (sec : Sector) (ops : List Op) :
    execFwd sec ops [] 0 0 = (0, 0) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [execFwd, stepOp_zero, ih]

theorem execFwd_xor (sec : Sector) (ops : List Op) (ms1 ms2 : List Nat) (s1 r1 s2 r2 : Nat) :
    execFwd sec ops (xorMasks ms1 ms2) (s1 ^^^ s2) (r1 ^^^ r2) =
    ((execFwd sec ops ms1 s1 r1).1 ^^^ (execFwd sec ops ms2 s2 r2).1,
     (execFwd sec ops ms1 s1 r1).2 ^^^ (execFwd sec ops ms2 s2 r2).2) := by
  induction ops generalizing ms1 ms2 s1 r1 s2 r2 with
  | nil => simp [execFwd]
  | cons op ops ih =>
    cases ms1 with
    | nil =>
      cases ms2 with
      | nil =>
        simp only [xorMasks, execFwd]
        rw [stepOp_xor]
        exact ih [] [] _ _ _ _
      | cons m2 ms2 =>
        simp only [xorMasks, execFwd]
        have hstep := stepWithMask_xor sec op 0 m2 s1 r1 s2 r2
        simp only [Nat.zero_xor] at hstep
        have h0 : stepWithMask sec op 0 s1 r1 = stepOp sec op s1 r1 := by
          unfold stepWithMask; cases opFaultBefore op <;> simp
        rw [h0] at hstep
        rw [hstep]
        exact ih [] ms2 _ _ _ _
    | cons m1 ms1 =>
      cases ms2 with
      | nil =>
        simp only [xorMasks, execFwd]
        have hstep := stepWithMask_xor sec op m1 0 s1 r1 s2 r2
        simp only [Nat.xor_zero] at hstep
        have h0 : stepWithMask sec op 0 s2 r2 = stepOp sec op s2 r2 := by
          unfold stepWithMask; cases opFaultBefore op <;> simp
        rw [h0] at hstep
        rw [hstep]
        simpa [xorMasks_nil_right] using ih ms1 [] (stepWithMask sec op m1 s1 r1).1 (stepWithMask sec op m1 s1 r1).2 (stepOp sec op s2 r2).1 (stepOp sec op s2 r2).2
      | cons m2 ms2 =>
        simp only [xorMasks, execFwd]
        rw [stepWithMask_xor]
        exact ih ms1 ms2 _ _ _ _

/-- Helper bit collector matching `lzLogical` / `lxLogical`. -/
private def bitCollectGo (f : Nat → Nat → Bool) (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => bitCollectGo f x k (acc ||| if f k x then (1 <<< k) else 0)

private theorem bitCollectGo_xor (n : Nat) (f : Nat → Nat → Bool)
    (hf : ∀ i a b, f i (a ^^^ b) = xor (f i a) (f i b)) (a b : Nat) :
    bitCollectGo f (a ^^^ b) n 0 = bitCollectGo f a n 0 ^^^ bitCollectGo f b n 0 := by
  have hbit : ∀ k x i, (bitCollectGo f x k 0).testBit i = (decide (i < k) && f i x) := by
    intro k x
    have hacc : ∀ m acc i, (bitCollectGo f x m acc).testBit i = (acc.testBit i || (decide (i < m) && f i x)) := by
      intro m
      induction m with
      | zero => intro acc i; simp [bitCollectGo]
      | succ m ih =>
        intro acc i
        simp only [bitCollectGo]
        rw [ih, Nat.testBit_or]
        by_cases hlt : i < m
        · have hlt' : i < m + 1 := Nat.lt_succ_of_lt hlt
          cases hfi : f m x
          · simp [hlt, hlt']
          · simp [hlt, hlt', Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
        · by_cases heq : i = m
          · subst heq
            cases hfm : f i x <;> simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
          · have hgt : ¬ i < m + 1 := by omega
            have hsub : i - m ≠ 0 := by omega
            have htb : (1 : Nat).testBit (i - m) = false := by
              cases hm : i - m with
              | zero => exact absurd hm hsub
              | succ t => simp [Nat.testBit_succ]
            cases hfm : f m x <;> simp [hlt, hgt, Nat.testBit_shiftLeft, htb]
    intro i
    simpa using hacc k 0 i
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, hbit n (a ^^^ b) i, hbit n a i, hbit n b i, hf i a b]
  by_cases hi : i < n <;> simp [hi]

private theorem lzLogical_eq_bitCollect (x : Nat) :
    lzLogical x = bitCollectGo (fun i y => dotGF2 72 (lzRow i) y) x 12 0 := by
  unfold lzLogical
  have h : ∀ k acc, lzLogical.go x k acc = bitCollectGo (fun i y => dotGF2 72 (lzRow i) y) x k acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih => intro acc; simp only [lzLogical.go, bitCollectGo, ih]
  exact h 12 0

private theorem lxLogical_eq_bitCollect (x : Nat) :
    lxLogical x = bitCollectGo (fun i y => dotGF2 72 (lxRow i) y) x 12 0 := by
  unfold lxLogical
  have h : ∀ k acc, lxLogical.go x k acc = bitCollectGo (fun i y => dotGF2 72 (lxRow i) y) x k acc := by
    intro k; induction k with
    | zero => intro acc; rfl
    | succ k ih => intro acc; simp only [lxLogical.go, bitCollectGo, ih]
  exact h 12 0

theorem lzLogical_xor (a b : Nat) : lzLogical (a ^^^ b) = lzLogical a ^^^ lzLogical b := by
  rw [lzLogical_eq_bitCollect, lzLogical_eq_bitCollect, lzLogical_eq_bitCollect]
  exact bitCollectGo_xor 12 (fun i x => dotGF2 72 (lzRow i) x) (fun i x y => dotGF2_xor_right 72 (lzRow i) x y) a b

theorem lxLogical_xor (a b : Nat) : lxLogical (a ^^^ b) = lxLogical a ^^^ lxLogical b := by
  rw [lxLogical_eq_bitCollect, lxLogical_eq_bitCollect, lxLogical_eq_bitCollect]
  exact bitCollectGo_xor 12 (fun i x => dotGF2 72 (lxRow i) x) (fun i x y => dotGF2_xor_right 72 (lxRow i) x y) a b

theorem packSig_xor (sec : Sector) (s1 r1 s2 r2 : Nat) :
    packSig sec (s1 ^^^ s2) (r1 ^^^ r2) = packSig sec s1 r1 ^^^ packSig sec s2 r2 := by
  unfold packSig packSigR
  have hobs : (match sec with | .X => lzLogical (s1 ^^^ s2) | .Z => lxLogical (s1 ^^^ s2)) =
              (match sec with | .X => lzLogical s1 | .Z => lxLogical s1) ^^^
              (match sec with | .X => lzLogical s2 | .Z => lxLogical s2) := by
    cases sec
    · exact lzLogical_xor s1 s2
    · exact lxLogical_xor s1 s2
  dsimp only
  rw [hobs]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
  cases ((1 <<< 288) - 1).testBit i <;> cases decide (288 ≤ i) <;>
    simp [Bool.xor_comm, bool_xor_left_comm]

theorem packSig_zero (sec : Sector) : packSig sec 0 0 = 0 := by
  unfold packSig packSigR
  cases sec
  · have : lzLogical 0 = 0 := by decide +kernel
    simp [this]
  · have : lxLogical 0 = 0 := by decide +kernel
    simp [this]

/-! ### Backward Sensitivity Propagator & Exact Adjoint Equivalence (`fwd_eq_bwd`) -/

/-- Terminal sensitivity vector for `nDet` detector bits: for data qubit `q < 72`,
    holds `(obsCol q) <<< nDet`; for ancillas `72..143`, holds `0`. -/
def initSensR (nDet : Nat) (sec : Sector) : Vec144 Nat :=
  (List.range 72).foldl (fun v q =>
    let obs := match sec with
      | .X => lzLogical (1 <<< q)
      | .Z => lxLogical (1 <<< q)
    v.set q (obs <<< nDet)) (Vec144.replicate 0)

abbrev initSens (sec : Sector) : Vec144 Nat := initSensR 288 sec

/-- Evaluate a sensitivity vector `S : Vec144 Nat` on a 144-bit Pauli frame `st`. -/
def evalSens (S : Vec144 Nat) (st : Nat) : Nat :=
  (List.range 144).foldl (fun acc q => if st.testBit q then acc ^^^ S.get q else acc) 0

theorem evalSens_zero (S : Vec144 Nat) : evalSens S 0 = 0 := by
  unfold evalSens
  have : ∀ k, (List.range k).foldl (fun acc q => if (0 : Nat).testBit q then acc ^^^ S.get q else acc) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih, Nat.zero_testBit]
      rfl
  exact this 144

theorem evalSens_xor (S : Vec144 Nat) (s1 s2 : Nat) :
    evalSens S (s1 ^^^ s2) = evalSens S s1 ^^^ evalSens S s2 := by
  unfold evalSens
  have hfold : ∀ k a1 a2,
      (List.range k).foldl (fun acc q => if (s1 ^^^ s2).testBit q then acc ^^^ S.get q else acc) (a1 ^^^ a2) =
      (List.range k).foldl (fun acc q => if s1.testBit q then acc ^^^ S.get q else acc) a1 ^^^
      (List.range k).foldl (fun acc q => if s2.testBit q then acc ^^^ S.get q else acc) a2 := by
    intro k
    induction k with
    | zero => intro a1 a2; rfl
    | succ k ih =>
      intro a1 a2
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih a1 a2, Nat.testBit_xor]
      cases s1.testBit k <;> cases s2.testBit k <;>
        simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]
  simpa using hfold 144 0 0

theorem evalSens_single (S : Vec144 Nat) (q : Nat) (hq : q < 144) :
    evalSens S (1 <<< q) = S.get q := by
  unfold evalSens
  have hfold : ∀ k,
      (List.range k).foldl (fun acc i => if (1 <<< q).testBit i then acc ^^^ S.get i else acc) 0 =
      if q < k then S.get q else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : q < k
      · have hne : ¬ (1 <<< q).testBit k = true := by
          rw [Nat.testBit_shiftLeft]
          have hsub : k - q ≠ 0 := by omega
          have htb : (1 : Nat).testBit (k - q) = false := by
            cases hm : k - q with
            | zero => exact absurd hm hsub
            | succ t => simp [Nat.testBit_succ]
          simp [htb]
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : q = k
        · subst heq
          simp [Nat.lt_irrefl, Nat.testBit_shiftLeft]
        · have hgt : ¬ q < k + 1 := by omega
          have hne : (1 <<< q).testBit k = false := by
            rw [Nat.testBit_shiftLeft]
            have : ¬ q ≤ k := by omega
            simp [this]
          simp [hlt, hgt, hne]
  rw [hfold 144]
  simp [hq]

/-- Single-operation backward sensitivity update `stepBwd sec op S`. -/
def stepBwd (sec : Sector) (op : Op) (S : Vec144 Nat) : Vec144 Nat :=
  match op with
  | .cnot ctrl tgt _ =>
    match sec with
    | .X => S.set ctrl (S.get ctrl ^^^ S.get tgt)
    | .Z => S.set tgt (S.get tgt ^^^ S.get ctrl)
  | .prepX j _ => S.set (xAncWire j) 0
  | .prepZ j _ => S.set (zAncWire j) 0
  | .measX j bit _ =>
    match sec with
    | .Z =>
      let q := xAncWire j
      S.set q (S.get q ^^^ (1 <<< bit))
    | .X => S
  | .measZ j bit _ =>
    match sec with
    | .X =>
      let q := zAncWire j
      S.set q (S.get q ^^^ (1 <<< bit))
    | .Z => S
  | .idle _ _ => S

/-- Parameterized well-formedness predicate: wire indices `< 144` and measurement bits `< nDet`. -/
def Op.wfR (nDet : Nat) : Op → Prop
  | .cnot ctrl tgt _ => ctrl < 144 ∧ tgt < 144 ∧ ctrl ≠ tgt
  | .prepX j _ => j < 36
  | .prepZ j _ => j < 36
  | .measX j bit _ => j < 36 ∧ bit < nDet
  | .measZ j bit _ => j < 36 ∧ bit < nDet
  | .idle q _ => q < 144

/-- Default 6-round (288-detector) well-formedness predicate. -/
abbrev Op.wf (op : Op) : Prop := op.wfR 288

private theorem evalSens_set_xor (S : Vec144 Nat) (p : Nat) (hp : p < 144) (delta st : Nat) :
    evalSens (S.set p (S.get p ^^^ delta)) st =
    evalSens S st ^^^ (if st.testBit p then delta else 0) := by
  unfold evalSens
  have hfold : ∀ k ≤ 144,
      (List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ (S.set p (S.get p ^^^ delta)).get q else acc) 0 =
      (List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ S.get q else acc) 0 ^^^
      (if p < k ∧ st.testBit p then delta else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk144 : k < 144 := hk
      have ih' := ih (Nat.le_of_lt hk144)
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih']
      rw [Vec144.get_set S p k _ hp hk144]
      by_cases hkp : k = p
      · subst hkp
        simp only [beq_self_eq_true, ↓reduceIte, Nat.lt_irrefl, false_and, Nat.xor_zero,
          Nat.lt_succ_self, true_and]
        cases st.testBit k <;> simp [Nat.xor_assoc]
      · have hbeq : (k == p) = false := beq_false_of_ne hkp
        have hiff : (p < k + 1) ↔ (p < k) := by omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hiff]
        cases st.testBit k <;> simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  simpa [hp] using hfold 144 (Nat.le_refl 144)

private theorem evalSens_set_zero (S : Vec144 Nat) (p : Nat) (hp : p < 144) (st : Nat) :
    evalSens (S.set p 0) st =
    evalSens S (if st.testBit p then st ^^^ (1 <<< p) else st) := by
  have h0 : (0 : Nat) = S.get p ^^^ S.get p := (Nat.xor_self (S.get p)).symm
  rw [h0, evalSens_set_xor S p hp (S.get p) st]
  cases htp : st.testBit p
  · simp
  · simp only [↓reduceIte, evalSens_xor, evalSens_single S p hp]

/-- Single-gate Forward = Backward Adjoint Identity:
    For EVERY well-formed gate `op`, sensitivity vector `S`, Pauli frame `st`, and
    measurement record `rec`:
      `evalSens S (stepOp sec op st rec).1 ^^^ (stepOp sec op st rec).2 =
       evalSens (stepBwd sec op S) st ^^^ rec`. -/
theorem stepBwd_adjoint {nDet : Nat} (sec : Sector) (op : Op) (hwf : op.wfR nDet) (S : Vec144 Nat) (st rec : Nat) :
    evalSens S (stepOp sec op st rec).1 ^^^ (stepOp sec op st rec).2 =
    evalSens (stepBwd sec op S) st ^^^ rec := by
  cases op with
  | cnot ctrl tgt noisy =>
    rcases hwf with ⟨hctrl, htgt, _⟩
    cases sec
    · simp only [stepOp, stepBwd]
      rw [evalSens_set_xor S ctrl hctrl (S.get tgt) st]
      cases st.testBit ctrl
      · simp
      · simp [evalSens_xor, evalSens_single S tgt htgt, Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
    · simp only [stepOp, stepBwd]
      rw [evalSens_set_xor S tgt htgt (S.get ctrl) st]
      cases st.testBit tgt
      · simp
      · simp [evalSens_xor, evalSens_single S ctrl hctrl, Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
  | prepX j noisy =>
    simp only [Op.wfR] at hwf
    have hj : xAncWire j < 144 := by simp [xAncWire]; omega
    simp only [stepOp, stepBwd]
    rw [evalSens_set_zero S (xAncWire j) hj st]
  | prepZ j noisy =>
    simp only [Op.wfR] at hwf
    have hj : zAncWire j < 144 := by simp [zAncWire]; omega
    simp only [stepOp, stepBwd]
    rw [evalSens_set_zero S (zAncWire j) hj st]
  | measX j bit noisy =>
    simp only [Op.wfR] at hwf
    have hj : xAncWire j < 144 := by simp [xAncWire]; omega
    cases sec
    · simp [stepOp, stepBwd]
    · simp only [stepOp, stepBwd]
      rw [evalSens_set_xor S (xAncWire j) hj (1 <<< bit) st]
      cases st.testBit (xAncWire j) <;>
        simp [Nat.xor_comm, nat_xor_left_comm]
  | measZ j bit noisy =>
    simp only [Op.wfR] at hwf
    have hj : zAncWire j < 144 := by simp [zAncWire]; omega
    cases sec
    · simp only [stepOp, stepBwd]
      rw [evalSens_set_xor S (zAncWire j) hj (1 <<< bit) st]
      cases st.testBit (zAncWire j) <;>
        simp [Nat.xor_comm, nat_xor_left_comm]
    · simp [stepOp, stepBwd]
  | idle q noisy => simp [stepOp, stepBwd]

/-- Propagate a sensitivity vector backward through a circuit `ops : List Op`. -/
def bwdSens (sec : Sector) : List Op → Vec144 Nat → Vec144 Nat
  | [], S => S
  | op :: ops, S => stepBwd sec op (bwdSens sec ops S)

/-- **Multi-gate Forward = Backward Adjoint Theorem** (for ANY well-formed circuit `ops`):
    Running `execFwd` with zero faults from initial frame `st` and record `rec`
    agrees with evaluating `bwdSens sec ops S` on `st`. -/
theorem fwd_eq_bwd_noiseless {nDet : Nat} (sec : Sector) (ops : List Op) (hwf : ∀ op ∈ ops, op.wfR nDet)
    (S : Vec144 Nat) (st rec : Nat) :
    evalSens S (execFwd sec ops [] st rec).1 ^^^ (execFwd sec ops [] st rec).2 =
    evalSens (bwdSens sec ops S) st ^^^ rec := by
  induction ops generalizing st rec with
  | nil => rfl
  | cons op ops ih =>
    simp only [execFwd, bwdSens]
    have hop : op.wfR nDet := hwf op (List.mem_cons_self ..)
    have hops : ∀ o ∈ ops, o.wfR nDet := fun o ho => hwf o (List.mem_cons_of_mem op ho)
    rw [ih hops, stepBwd_adjoint sec op hop]

/-- **Single-Pass Backward Execution with Fault History:**
    Walks `ops` backward ONCE, maintaining `S` and accumulating the XOR of every
    injected fault mask's exact forward signature (`evalSens S_at_site m`). -/
def bwdEvalHistory (sec : Sector) : List Op → List Nat → Vec144 Nat → Vec144 Nat × Nat
  | [], _, S => (S, 0)
  | op :: ops, ms, S =>
    let m := ms.headD 0
    let ms' := ms.tail
    let (S_after, acc_rest) := bwdEvalHistory sec ops ms' S
    let S_before := stepBwd sec op S_after
    let contrib := if opFaultBefore op then evalSens S_before m else evalSens S_after m
    (S_before, contrib ^^^ acc_rest)

theorem bwdEvalHistory_fst (sec : Sector) (ops : List Op) (ms : List Nat) (S : Vec144 Nat) :
    (bwdEvalHistory sec ops ms S).1 = bwdSens sec ops S := by
  induction ops generalizing ms with
  | nil => rfl
  | cons op ops ih =>
    simp only [bwdEvalHistory, bwdSens, ih]

/-- **Main Forward = Backward History Equivalence Theorem:**
    For ANY well-formed circuit `ops`, ANY fault-mask history `ms`, ANY terminal
    sensitivity `S`, and ANY initial `(st, rec)`:
      `evalSens S (execFwd sec ops ms st rec).1 ^^^ (execFwd sec ops ms st rec).2
       = evalSens (bwdSens sec ops S) st ^^^ rec ^^^ (bwdEvalHistory sec ops ms S).2`.
    Setting `st = 0, rec = 0` and `S = initSensR nDet sec`, this proves that the forward
    signature of ANY multi-location fault history equals the XOR of its single-location
    backward-sensitivity signatures! -/
theorem fwd_eq_bwd_history {nDet : Nat} (sec : Sector) (ops : List Op) (hwf : ∀ op ∈ ops, op.wfR nDet)
    (ms : List Nat) (S : Vec144 Nat) (st rec : Nat) :
    evalSens S (execFwd sec ops ms st rec).1 ^^^ (execFwd sec ops ms st rec).2 =
    evalSens (bwdSens sec ops S) st ^^^ rec ^^^ (bwdEvalHistory sec ops ms S).2 := by
  induction ops generalizing ms st rec with
  | nil => simp [execFwd, bwdSens, bwdEvalHistory]
  | cons op ops ih =>
    have hop : op.wfR nDet := hwf op (List.mem_cons_self ..)
    have hops : ∀ o ∈ ops, o.wfR nDet := fun o ho => hwf o (List.mem_cons_of_mem op ho)
    cases ms with
    | nil =>
      simp only [execFwd, bwdSens, bwdEvalHistory, List.headD_nil, List.tail_nil]
      rw [bwdEvalHistory_fst, ih hops []]
      have h0 : (if opFaultBefore op then evalSens (stepBwd sec op (bwdSens sec ops S)) 0
                 else evalSens (bwdSens sec ops S) 0) = 0 := by
        cases opFaultBefore op <;> simp [evalSens_zero]
      rw [h0, Nat.zero_xor, stepBwd_adjoint sec op hop]
    | cons m ms =>
      simp only [execFwd, bwdSens, bwdEvalHistory, List.headD_cons, List.tail_cons]
      rw [bwdEvalHistory_fst, ih hops ms]
      unfold stepWithMask
      cases hbef : opFaultBefore op
      · simp only [Bool.false_eq_true, ↓reduceIte, evalSens_xor]
        have hadj := stepBwd_adjoint sec op hop (bwdSens sec ops S) st rec
        rw [← hadj]
        simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]
      · simp only [↓reduceIte]
        rw [stepBwd_adjoint sec op hop, evalSens_xor]
        simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm]

private theorem initSensR_get (nDet : Nat) (sec : Sector) (q : Nat) (hq : q < 144) :
    (initSensR nDet sec).get q =
    if q < 72 then (match sec with | .X => lzLogical (1 <<< q) | .Z => lxLogical (1 <<< q)) <<< nDet else 0 := by
  unfold initSensR
  have hfold : ∀ k ≤ 72,
      ((List.range k).foldl (fun (v : Vec144 Nat) i =>
        let obs := match sec with | .X => lzLogical (1 <<< i) | .Z => lxLogical (1 <<< i)
        v.set i (obs <<< nDet)) (Vec144.replicate 0)).get q =
      if q < k then (match sec with | .X => lzLogical (1 <<< q) | .Z => lxLogical (1 <<< q)) <<< nDet else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
      exact Vec144.get_replicate 0 q
    | succ k ih =>
      have hk72 : k < 72 := hk
      have hk144 : k < 144 := by omega
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Vec144.get_set _ k q _ hk144 hq, ih (Nat.le_of_lt hk72)]
      by_cases hqk : q = k
      · subst hqk; simp
      · have hbeq : (q == k) = false := beq_false_of_ne hqk
        have hiff : (q < k + 1) ↔ (q < k) := by omega
        simp [hbeq, hiff]
  exact hfold 72 (Nat.le_refl 72)

private theorem obs_zero (sec : Sector) :
    (match sec with | .X => lzLogical 0 | .Z => lxLogical 0) = 0 := by
  cases sec
  · decide +kernel
  · decide +kernel

private theorem obs_mask72 (sec : Sector) (x : Nat) :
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
    have hrec : ∀ k acc,
        lzLogical.go x k acc = lzLogical.go (x &&& ((1 <<< 72) - 1)) k acc := by
      intro k; induction k with
      | zero => intro acc; rfl
      | succ k ih => intro acc; simp only [lzLogical.go, hdot, ih]
    exact hrec 12 0
  · unfold lxLogical
    have hrec : ∀ k acc,
        lxLogical.go x k acc = lxLogical.go (x &&& ((1 <<< 72) - 1)) k acc := by
      intro k; induction k with
      | zero => intro acc; rfl
      | succ k ih => intro acc; simp only [lxLogical.go, hdot, ih]
    exact hrec 12 0

/-- Terminal sensitivity agreement for arbitrary detector bit-width `nDet`:
    for any frame `st` and record `rec < 2^nDet`,
    `evalSens (initSensR nDet sec) st ^^^ rec = packSigR nDet sec st rec`. -/
theorem evalSens_initSensR_eq_packSigR (nDet : Nat) (sec : Sector) (st rec : Nat) (hrec : rec < 2 ^ nDet) :
    evalSens (initSensR nDet sec) st ^^^ rec = packSigR nDet sec st rec := by
  have h1shl : (1 : Nat) <<< nDet = 2 ^ nDet := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h1shl72 : (1 : Nat) <<< 72 = 2 ^ 72 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hrec_mask : rec &&& ((1 <<< nDet) - 1) = rec := by
    rw [h1shl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hrec]
  unfold packSigR
  dsimp only
  rw [hrec_mask, Nat.xor_comm rec]
  apply congrArg (· ^^^ rec)
  have hfold_eq : ∀ k ≤ 144,
      (List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ (initSensR nDet sec).get q else acc) 0 =
      ((match sec with
        | .X => lzLogical ((List.range (min k 72)).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0)
        | .Z => lxLogical ((List.range (min k 72)).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0)) <<< nDet) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.zero_min]
      rw [obs_zero sec]; simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hk), initSensR_get nDet sec k hk]
      by_cases hk72 : k < 72
      · have hmin1 : min (k + 1) 72 = k + 1 := by omega
        have hmin2 : min k 72 = k := by omega
        rw [hmin1, hmin2, List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, hk72, ↓reduceIte]
        cases st.testBit k
        · rfl
        · simp only [↓reduceIte]
          cases sec
          · simp only [lzLogical_xor, Nat.shiftLeft_xor_distrib]
          · simp only [lxLogical_xor, Nat.shiftLeft_xor_distrib]
      · have hmin1 : min (k + 1) 72 = 72 := by omega
        have hmin2 : min k 72 = 72 := by omega
        rw [hmin1, hmin2]
        simp [hk72]
  have h144 := hfold_eq 144 (Nat.le_refl 144)
  simp only [show min 144 72 = 72 from rfl] at h144
  unfold evalSens
  rw [h144]
  apply congrArg (· <<< nDet)
  have hlt72 : st &&& ((1 <<< 72) - 1) < 2 ^ 72 := by
    rw [h1shl72, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt st (Nat.pow_pos (by omega))
  have hbits := nat_eq_xor_bits 72 (st &&& ((1 <<< 72) - 1)) hlt72
  have hsame : (List.range 72).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0 =
               (List.range 72).foldl (fun acc q => if (st &&& ((1 <<< 72) - 1)).testBit q then acc ^^^ (1 <<< q) else acc) 0 := by
    have hgo : ∀ k ≤ 72,
        (List.range k).foldl (fun acc q => if st.testBit q then acc ^^^ (1 <<< q) else acc) 0 =
        (List.range k).foldl (fun acc q => if (st &&& ((1 <<< 72) - 1)).testBit q then acc ^^^ (1 <<< q) else acc) 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hk)]
        have hbit : (st &&& ((1 <<< 72) - 1)).testBit k = st.testBit k := by
          rw [Nat.testBit_and, h1shl72, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : k < 72), Bool.and_true]
        rw [hbit]
    exact hgo 72 (Nat.le_refl 72)
  rw [hsame, ← hbits]
  cases sec
  · exact (obs_mask72 Sector.X st).symm
  · exact (obs_mask72 Sector.Z st).symm

theorem evalSens_initSens_eq_packSig (sec : Sector) (st rec : Nat) (hrec : rec < 2 ^ 288) :
    evalSens (initSens sec) st ^^^ rec = packSig sec st rec :=
  evalSens_initSensR_eq_packSigR 288 sec st rec hrec

/-- Sparsified detector record from `nDet` raw check measurements (`36` checks/cycle):
    - cycle 0: `det[0, j] = raw[0, j]`
    - cycle `c + 1`: `det[c + 1, j] = raw[c + 1, j] ^^^ raw[c, j]`. -/
def sparsifyDetR (nDet : Nat) (raw : Nat) : Nat :=
  (raw &&& ((1 <<< nDet) - 1)) ^^^ ((raw <<< 36) &&& ((1 <<< nDet) - 1))

abbrev sparsifyDet (raw : Nat) : Nat := sparsifyDetR 288 raw

/-- **Parameterized Detector Equivalence Theorem:**
    For any `nDet`-bit raw measurement record `raw < 2^nDet`, all `nDet` sparsified
    detectors are zero IF AND ONLY IF all `nDet` raw check measurements are zero! -/
theorem sparsifyDetR_eq_zero_iff (nDet : Nat) (raw : Nat) (hraw : raw < 2 ^ nDet) :
    sparsifyDetR nDet raw = 0 ↔ raw = 0 := by
  have h1shl : (1 : Nat) <<< nDet = 2 ^ nDet := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  constructor
  · intro h
    have hcyc : ∀ c j, j < 36 → 36 * c + j < nDet → raw.testBit (36 * c + j) = false := by
      intro c
      induction c with
      | zero =>
        intro j hj hlt
        have hbit : (sparsifyDetR nDet raw).testBit j = false := by rw [h]; exact Nat.zero_testBit j
        unfold sparsifyDetR at hbit
        rw [h1shl, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : j < nDet),
            Bool.and_true, Bool.and_true, Nat.testBit_shiftLeft,
            decide_eq_false (by omega : ¬ 36 ≤ j), Bool.false_and, Bool.xor_false] at hbit
        simpa using hbit
      | succ c ih =>
        intro j hj hlt
        have hbit : (sparsifyDetR nDet raw).testBit (36 * (c + 1) + j) = false := by
          rw [h]; exact Nat.zero_testBit _
        unfold sparsifyDetR at hbit
        rw [h1shl, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true hlt,
            Bool.and_true, Bool.and_true, Nat.testBit_shiftLeft,
            decide_eq_true (by omega : 36 ≤ 36 * (c + 1) + j)] at hbit
        have hsub : 36 * (c + 1) + j - 36 = 36 * c + j := by omega
        rw [hsub, Bool.true_and, ih j hj (by omega), Bool.xor_false] at hbit
        exact hbit
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < nDet
    · have hdiv : 36 * (i / 36) + i % 36 = i := by omega
      rw [← hdiv]
      exact hcyc (i / 36) (i % 36) (by omega) (by omega)
    · have hge : nDet ≤ i := Nat.le_of_not_lt hi
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hraw (Nat.pow_le_pow_right (by omega) hge))
  · intro h; subst h; unfold sparsifyDetR; simp

theorem sparsifyDet_eq_zero_iff (raw : Nat) (hraw : raw < 2 ^ 288) :
    sparsifyDet raw = 0 ↔ raw = 0 :=
  sparsifyDetR_eq_zero_iff 288 raw hraw

/-! ### IBM fa77e33 BB72 Schedules & Parameterized `R`-Round Circuit -/

/-- A depth-7 syndrome-extraction schedule `(sX, sZ)` where `sX[t]` is the neighbor
    direction (or `none` for idle) of X-checks in slot `t ∈ 0..6`, and `sZ[t]` for Z-checks. -/
structure Schedule where
  sX : Fin 7 → Option Nat
  sZ : Fin 7 → Option Nat

/-- IBM's pinned standard schedule from `sbravyi/BivariateBicycleCodes@fa77e33/decoder_setup.py` (`d_circ = 6`):
    `sX = ['idle', 1, 4, 3, 5, 0, 2]`, `sZ = [3, 5, 0, 1, 2, 4, 'idle']`. -/
def ibmStandardSchedule : Schedule where
  sX | 0 => none | 1 => some 1 | 2 => some 4 | 3 => some 3
     | 4 => some 5 | 5 => some 0 | 6 => some 2
  sZ | 0 => some 3 | 1 => some 5 | 2 => some 0 | 3 => some 1
     | 4 => some 2 | 5 => some 4 | 6 => none

/-- Distinct valid depth-7 BB72 schedule preserving full circuit distance (`d_circ = 6`):
    `sX = ['idle', 0, 3, 4, 5, 1, 2]`, `sZ = [4, 5, 0, 1, 2, 3, 'idle']`. -/
def altGoodD6Schedule : Schedule where
  sX | 0 => none | 1 => some 0 | 2 => some 3 | 3 => some 4
     | 4 => some 5 | 5 => some 1 | 6 => some 2
  sZ | 0 => some 4 | 1 => some 5 | 2 => some 0 | 3 => some 1
     | 4 => some 2 | 5 => some 3 | 6 => none

/-- Valid depth-7 BB72 hook-error schedule degrading circuit distance to `d_circ = 5`:
    `sX = ['idle', 0, 3, 1, 5, 2, 4]`, `sZ = [1, 5, 2, 4, 0, 3, 'idle']`. -/
def hookD5Schedule : Schedule where
  sX | 0 => none | 1 => some 0 | 2 => some 3 | 3 => some 1
     | 4 => some 5 | 5 => some 2 | 6 => some 4
  sZ | 0 => some 1 | 1 => some 5 | 2 => some 2 | 3 => some 4
     | 4 => some 0 | 5 => some 3 | 6 => none

/-- Valid depth-7 BB72 hook-error schedule degrading circuit distance to `d_circ = 4`:
    `sX = ['idle', 0, 5, 1, 3, 2, 4]`, `sZ = [1, 5, 0, 4, 2, 3, 'idle']`. -/
def hookD4Schedule : Schedule where
  sX | 0 => none | 1 => some 0 | 2 => some 5 | 3 => some 1
     | 4 => some 3 | 5 => some 2 | 6 => some 4
  sZ | 0 => some 1 | 1 => some 5 | 2 => some 0 | 3 => some 4
     | 4 => some 2 | 5 => some 3 | 6 => none

/-- Valid depth-7 BB72 hook-error schedule degrading circuit distance to `d_circ = 3`:
    `sX = ['idle', 0, 3, 1, 4, 2, 5]`, `sZ = [2, 5, 1, 4, 0, 3, 'idle']`. -/
def comparisonD3Schedule : Schedule where
  sX | 0 => none | 1 => some 0 | 2 => some 3 | 3 => some 1
     | 4 => some 4 | 5 => some 2 | 6 => some 5
  sZ | 0 => some 2 | 1 => some 5 | 2 => some 1 | 3 => some 4
     | 4 => some 0 | 5 => some 3 | 6 => none

/-- Build one complete 8-slot syndrome-extraction cycle matching IBM's
    `sbravyi/BivariateBicycleCodes@fa77e33/decoder_setup.py` lines 209-265 verbatim. -/
def ibmCycle (sched : Schedule) (cyc : Nat) (noisy : Bool) : List Op :=
  -- Slot 0: PrepX on all 36 X-checks, CNOT_Z for sZ[0], IDLE on unused data
  let s0_prepX := (List.range 36).map (fun j => Op.prepX j noisy)
  let s0_cnotZ := match sched.sZ 0 with
    | none => []
    | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy)
  let busy0 := match sched.sZ 0 with
    | none => []
    | some d => (List.range 36).map (fun j => zNb j d)
  let s0_idle := (List.range 72).filter (fun q => !busy0.contains q) |>.map (fun q => Op.idle q noisy)

  -- Slots 1..5: CNOT_X for sX[t], then CNOT_Z for sZ[t]
  let s15 := ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩] : List (Fin 7)).flatMap fun t =>
    let cx := match sched.sX t with
      | none => []
      | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy)
    let cz := match sched.sZ t with
      | none => []
      | some d => (List.range 36).map (fun j => Op.cnot (dataWire (zNb j d)) (zAncWire j) noisy)
    cx ++ cz

  -- Slot 6: MeasZ on all 36 Z-checks, CNOT_X for sX[6], IDLE on unused data
  let s6_measZ := (List.range 36).map (fun j => Op.measZ j (36 * cyc + j) noisy)
  let s6_cnotX := match sched.sX 6 with
    | none => []
    | some d => (List.range 36).map (fun j => Op.cnot (xAncWire j) (dataWire (xNb j d)) noisy)
  let busy6 := match sched.sX 6 with
    | none => []
    | some d => (List.range 36).map (fun j => xNb j d)
  let s6_idle := (List.range 72).filter (fun q => !busy6.contains q) |>.map (fun q => Op.idle q noisy)

  -- Slot 7: all 72 data qubits IDLE, MeasX on all 36 X-checks, PrepZ on all 36 Z-checks
  let s7_idle := (List.range 72).map (fun q => Op.idle q noisy)
  let s7_measX := (List.range 36).map (fun j => Op.measX j (36 * cyc + j) noisy)
  let s7_prepZ := (List.range 36).map (fun j => Op.prepZ j noisy)

  s0_prepX ++ s0_cnotZ ++ s0_idle ++ s15 ++ s6_measZ ++ s6_cnotX ++ s6_idle ++ s7_idle ++ s7_measX ++ s7_prepZ

/-- Parameterized `R`-round IBM BB72 memory circuit:
    `R` noisy cycles (`cyc = 0 .. R - 1`) followed by 2 noiseless tail cycles (`cyc = R, R + 1`). -/
def ibmBB72CircuitR (R : Nat) (sched : Schedule := ibmStandardSchedule) : List Op :=
  (List.range R).flatMap (fun c => ibmCycle sched c true) ++
  ibmCycle sched R false ++
  ibmCycle sched (R + 1) false

/-- Full IBM `fa77e33` 6-round BB72 memory circuit (`ibmBB72CircuitR 6`). -/
abbrev ibmBB72Circuit (sched : Schedule := ibmStandardSchedule) : List Op :=
  ibmBB72CircuitR 6 sched

/-- Tail-recursive well-formedness checker for `Op.wfR nDet`. -/
def checkOpWfR (nDet : Nat) (op : Op) : Bool :=
  match op with
  | .cnot ctrl tgt _ => decide (ctrl < 144 ∧ tgt < 144 ∧ ctrl ≠ tgt)
  | .prepX j _ => decide (j < 36)
  | .prepZ j _ => decide (j < 36)
  | .measX j bit _ => decide (j < 36 ∧ bit < nDet)
  | .measZ j bit _ => decide (j < 36 ∧ bit < nDet)
  | .idle q _ => decide (q < 144)

theorem checkOpWfR_sound (nDet : Nat) (op : Op) (h : checkOpWfR nDet op = true) : op.wfR nDet := by
  cases op <;> simp only [checkOpWfR, Op.wfR] at h ⊢ <;> exact of_decide_eq_true h

end BB72CircuitDistance
