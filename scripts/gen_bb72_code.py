"""Generate BB72CircuitDistance/BB72Code.lean with exact IBM fa77e33 BB72
polynomials, check matrices, canonical logical bases (LX, LZ), verified
72x72 completeness decomposition witnesses, and Z6 x Z6 translation symmetry."""
from __future__ import annotations

import sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import day1_day2_audit as A


def bits_to_mat(rows, n=72):
    return np.array([[(v >> j) & 1 for j in range(n)] for v in rows], dtype=int)


def mat_to_bits(M):
    return [sum(int(M[r, j]) << j for j in range(M.shape[1])) for r in range(M.shape[0])]


def gf2_inv(M):
    n = M.shape[0]
    M_ = np.hstack([M.copy() % 2, np.eye(n, dtype=int)])
    for col in range(n):
        piv = next(r for r in range(col, n) if M_[r, col] == 1)
        M_[[col, piv]] = M_[[piv, col]]
        for r in range(n):
            if r != col and M_[r, col] == 1:
                M_[r] ^= M_[col]
    return M_[:, n:]


def indep_idxs(rows):
    basis, pivots, idxs = [], [], []
    for idx, v in enumerate(rows):
        w = v
        for b, p in zip(basis, pivots):
            if (w >> p) & 1:
                w ^= b
        if w:
            p = w.bit_length() - 1
            for i in range(len(basis)):
                if (basis[i] >> p) & 1:
                    basis[i] ^= w
            basis.append(w)
            pivots.append(p)
            idxs.append(idx)
    return idxs


def build_decomp(H_stab, L_stab, H_opp, L_opp):
    i_s = indep_idxs(H_stab)
    i_o = indep_idxs(H_opp)
    Hs = bits_to_mat([H_stab[i] for i in i_s])
    Ls = bits_to_mat(L_stab)
    Ho = bits_to_mat([H_opp[i] for i in i_o])
    Lo = bits_to_mat(L_opp)
    _, pivs = A._rref(list(L_opp) + [H_opp[i] for i in i_o])
    extra = bits_to_mat([1 << j for j in range(72) if j not in set(pivs)])
    C0 = np.vstack([extra, Lo, Ho])
    C0_inv = gf2_inv(C0)
    W = C0_inv[:, 42:].T
    B = np.vstack([Hs, Ls, W])
    B_inv = gf2_inv(B)
    C = B_inv.T
    assert np.array_equal(C[30:42], Lo)
    assert np.array_equal(C[42:72], Ho)
    assert np.array_equal((C.T @ B) % 2, np.eye(72, dtype=int))
    return i_s, i_o, mat_to_bits(C[:30]), mat_to_bits(W)


def fmt_nat_list(xs):
    return "[" + ",\n  ".join(hex(x) for x in xs) + "]"


def main():
    lx, lz = A.css_logicals(A.HX_MASKS, A.HZ_MASKS, 72)
    ix, iz, rx, wz = build_decomp(A.HX_MASKS, lx, A.HZ_MASKS, lz)
    iz2, ix2, rz, wx = build_decomp(A.HZ_MASKS, lz, A.HX_MASKS, lx)
    assert ix == ix2 and iz == iz2

    code = f'''/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
The [[72, 12, 6]] Bivariate Bicycle (BB72) CSS code directly from IBM's pinned
sbravyi/BivariateBicycleCodes@fa77e33 polynomials:
  ell = 6, m = 6, A = x^3 + y + y^2, B = y^3 + x + x^2.
Includes kernel-checked CSS orthogonality, symplectic logical basis duality,
complete logical-operator coverage (ker(H_Z) ∩ ker(L_Z) = rowspan(H_X) and dual),
and Z_6 x Z_6 torus translation symmetry.
-/
import BB72CircuitDistance.BitOps

namespace BB72CircuitDistance

/-- Data qubit index `(block, x, y)` packed into `0..71` (`36*b + 6*x + y`). -/
def dataIdx (b x y : Nat) : Nat :=
  36 * (b % 2) + 6 * (x % 6) + (y % 6)

/-- Check index `(x, y)` packed into `0..35` (`6*x + y`). -/
def checkIdx (x y : Nat) : Nat :=
  6 * (x % 6) + (y % 6)

/-- IBM fa77e33 Tanner-graph neighbor `dir ∈ 0..5` of X-check `c ∈ 0..35`.
    Matches `decoder_setup.py` lines 184-193 verbatim. -/
def xNb (c dir : Nat) : Nat :=
  let x := (c / 6) % 6
  let y := c % 6
  match dir with
  | 0 => dataIdx 0 (x + 3) y
  | 1 => dataIdx 0 x (y + 1)
  | 2 => dataIdx 0 x (y + 2)
  | 3 => dataIdx 1 x (y + 3)
  | 4 => dataIdx 1 (x + 1) y
  | _ => dataIdx 1 (x + 2) y

/-- IBM fa77e33 Tanner-graph neighbor `dir ∈ 0..5` of Z-check `c ∈ 0..35`.
    Matches `decoder_setup.py` lines 196-205 verbatim. -/
def zNb (c dir : Nat) : Nat :=
  let x := (c / 6) % 6
  let y := c % 6
  match dir with
  | 0 => dataIdx 0 x (y + 3)
  | 1 => dataIdx 0 (x + 5) y
  | 2 => dataIdx 0 (x + 4) y
  | 3 => dataIdx 1 (x + 3) y
  | 4 => dataIdx 1 x (y + 5)
  | _ => dataIdx 1 x (y + 4)

/-- 72-bit support mask of X-check `c ∈ 0..35` (`H_X = [A | B]`). -/
def hxRow (c : Nat) : Nat :=
  (1 <<< xNb c 0) ||| (1 <<< xNb c 1) ||| (1 <<< xNb c 2) |||
  (1 <<< xNb c 3) ||| (1 <<< xNb c 4) ||| (1 <<< xNb c 5)

/-- 72-bit support mask of Z-check `c ∈ 0..35` (`H_Z = [B^T | A^T]`). -/
def hzRow (c : Nat) : Nat :=
  (1 <<< zNb c 0) ||| (1 <<< zNb c 1) ||| (1 <<< zNb c 2) |||
  (1 <<< zNb c 3) ||| (1 <<< zNb c 4) ||| (1 <<< zNb c 5)

/-- Canonical 12 logical X operators of BB72 (72-bit masks). -/
def lxRows : List Nat :=
  {fmt_nat_list(lx)}

/-- Canonical 12 logical Z operators of BB72 (72-bit masks). -/
def lzRows : List Nat :=
  {fmt_nat_list(lz)}

def lxRow (a : Nat) : Nat := lxRows.getD a 0
def lzRow (a : Nat) : Nat := lzRows.getD a 0

/-- 36-bit Z-check syndrome of a 72-bit X data error `e`. -/
def hzSyndrome (e : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc =>
      let bit := if dotGF2 72 (hzRow c) e then (1 <<< c) else 0
      go c (acc ||| bit)
  go 36 0

/-- 36-bit X-check syndrome of a 72-bit Z data error `e`. -/
def hxSyndrome (e : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc =>
      let bit := if dotGF2 72 (hxRow c) e then (1 <<< c) else 0
      go c (acc ||| bit)
  go 36 0

/-- 12-bit logical Z observable parity of a 72-bit X data error `e`. -/
def lzLogical (e : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | a + 1, acc =>
      let bit := if dotGF2 72 (lzRow a) e then (1 <<< a) else 0
      go a (acc ||| bit)
  go 12 0

/-- 12-bit logical X observable parity of a 72-bit Z data error `e`. -/
def lxLogical (e : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | a + 1, acc =>
      let bit := if dotGF2 72 (lxRow a) e then (1 <<< a) else 0
      go a (acc ||| bit)
  go 12 0

/-! ### Kernel-checked CSS orthogonality and symplectic logical duality -/

private def allFin (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go n

private theorem allFin_sound (n : Nat) (p : Nat → Bool) (h : allFin n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    simp only [allFin, allFin.go, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

theorem hx_hz_orthogonal :
    ∀ cx < 36, ∀ cz < 36, dotGF2 72 (hxRow cx) (hzRow cz) = false := by
  have h : allFin 36 (fun cx => allFin 36 (fun cz => !parity128 (hxRow cx &&& hzRow cz))) = true := by
    decide +kernel
  have hlt : allFin 36 (fun cx => decide (hxRow cx < 2 ^ 72)) = true := by decide +kernel
  intro cx hcx cz hcz
  have h1 := allFin_sound 36 _ h cx hcx
  have h2 := allFin_sound 36 _ h1 cz hcz
  have hcxlt : hxRow cx < 2 ^ 72 := of_decide_eq_true (allFin_sound 36 _ hlt cx hcx)
  rw [dotGF2_eq_of_lt (by omega : 72 ≤ 128) hcxlt, dotGF2_128_eq_fast]
  cases hp : parity128 (hxRow cx &&& hzRow cz) with
  | false => rfl
  | true => simp [hp] at h2

theorem hx_lz_orthogonal :
    ∀ cx < 36, ∀ a < 12, dotGF2 72 (hxRow cx) (lzRow a) = false := by
  have h : allFin 36 (fun cx => allFin 12 (fun a => !parity128 (hxRow cx &&& lzRow a))) = true := by
    decide +kernel
  have hlt : allFin 36 (fun cx => decide (hxRow cx < 2 ^ 72)) = true := by decide +kernel
  intro cx hcx a ha
  have h1 := allFin_sound 36 _ h cx hcx
  have h2 := allFin_sound 12 _ h1 a ha
  have hcxlt : hxRow cx < 2 ^ 72 := of_decide_eq_true (allFin_sound 36 _ hlt cx hcx)
  rw [dotGF2_eq_of_lt (by omega : 72 ≤ 128) hcxlt, dotGF2_128_eq_fast]
  cases hp : parity128 (hxRow cx &&& lzRow a) with
  | false => rfl
  | true => simp [hp] at h2

theorem lx_hz_orthogonal :
    ∀ a < 12, ∀ cz < 36, dotGF2 72 (lxRow a) (hzRow cz) = false := by
  have h : allFin 12 (fun a => allFin 36 (fun cz => !parity128 (lxRow a &&& hzRow cz))) = true := by
    decide +kernel
  have hlt : allFin 12 (fun a => decide (lxRow a < 2 ^ 72)) = true := by decide +kernel
  intro a ha cz hcz
  have h1 := allFin_sound 12 _ h a ha
  have h2 := allFin_sound 36 _ h1 cz hcz
  have halt : lxRow a < 2 ^ 72 := of_decide_eq_true (allFin_sound 12 _ hlt a ha)
  rw [dotGF2_eq_of_lt (by omega : 72 ≤ 128) halt, dotGF2_128_eq_fast]
  cases hp : parity128 (lxRow a &&& hzRow cz) with
  | false => rfl
  | true => simp [hp] at h2

theorem lx_lz_symplectic :
    ∀ a < 12, ∀ b < 12, dotGF2 72 (lxRow a) (lzRow b) = (a == b) := by
  have h : allFin 12 (fun a => allFin 12 (fun b => parity128 (lxRow a &&& lzRow b) == (a == b))) = true := by
    decide +kernel
  have hlt : allFin 12 (fun a => decide (lxRow a < 2 ^ 72)) = true := by decide +kernel
  intro a ha b hb
  have h1 := allFin_sound 12 _ h a ha
  have halt : lxRow a < 2 ^ 72 := of_decide_eq_true (allFin_sound 12 _ hlt a ha)
  rw [dotGF2_eq_of_lt (by omega : 72 ≤ 128) halt, dotGF2_128_eq_fast]
  exact beq_iff_eq.mp (allFin_sound 12 _ h1 b hb)

/-! ### Complete logical-operator coverage:
    `ker(H_Z) ∩ ker(L_Z) = rowspan(H_X)` and `ker(H_X) ∩ ker(L_X) = rowspan(H_Z)` -/

/-- Indices of 30 linearly independent rows of `H_X` (and `H_Z`). -/
def indepCheckIdxs : List Nat := {ix}

/-- Stabilizer-reconstruction dual rows `R_X` (30 rows) and syndrome-complement rows `W_Z` (30 rows). -/
def rxDualRows : List Nat :=
  {fmt_nat_list(rx)}

def wzCompRows : List Nat :=
  {fmt_nat_list(wz)}

/-- Stabilizer-reconstruction dual rows `R_Z` (30 rows) and syndrome-complement rows `W_X` (30 rows). -/
def rzDualRows : List Nat :=
  {fmt_nat_list(rz)}

def wxCompRows : List Nat :=
  {fmt_nat_list(wx)}

/-- Linear combination of `rows` weighted by `<duals[i], e>`. -/
def linCombDot (duals rows : List Nat) (e : Nat) : Nat :=
  match duals, rows with
  | d :: ds, r :: rs =>
    (if dotGF2 72 d e then r else 0) ^^^ linCombDot ds rs e
  | _, _ => 0

theorem linCombDot_zero (duals rows : List Nat) :
    linCombDot duals rows 0 = 0 := by
  induction duals generalizing rows with
  | nil => rfl
  | cons d ds ih =>
    cases rows with
    | nil => rfl
    | cons r rs => simp [linCombDot, dotGF2_zero_right, ih]

theorem linCombDot_xor (duals rows : List Nat) (e1 e2 : Nat) :
    linCombDot duals rows (e1 ^^^ e2) =
    linCombDot duals rows e1 ^^^ linCombDot duals rows e2 := by
  induction duals generalizing rows with
  | nil => simp [linCombDot]
  | cons d ds ih =>
    cases rows with
    | nil => simp [linCombDot]
    | cons r rs =>
      simp only [linCombDot, dotGF2_xor_right, ih]
      cases dotGF2 72 d e1 <;> cases dotGF2 72 d e2 <;>
        simp [Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]

/-- Helper: decompose `e` into low-72-bit basis vectors. -/
def mask72 (e : Nat) : Nat := e &&& ((1 <<< 72) - 1)

def hxIndepRows : List Nat := indepCheckIdxs.map hxRow
def hzIndepRows : List Nat := indepCheckIdxs.map hzRow

/-- Predicate: `e` lies in the GF(2) row span of `rows`. -/
def InRowSpan (rows : List Nat) (e : Nat) : Prop :=
  ∃ coeffs : List Bool, coeffs.length = rows.length ∧
    e = (List.zipWith (fun b r => if b then r else 0) coeffs rows).foldl (· ^^^ ·) 0

private theorem linCombDot_inRowSpan (duals rows : List Nat) (hlen : duals.length = rows.length) (e : Nat) :
    InRowSpan rows (linCombDot duals rows e) := by
  refine ⟨duals.map (fun d => dotGF2 72 d e), by simp [hlen], ?_⟩
  have hfold : ∀ (ds rs : List Nat), ds.length = rs.length →
      linCombDot ds rs e = xorList (List.zipWith (fun b r => if b then r else 0) (ds.map (fun d => dotGF2 72 d e)) rs) := by
    intro ds rs h
    induction ds generalizing rs with
    | nil =>
      cases rs with
      | nil => rfl
      | cons _ _ => simp at h
    | cons d ds ih =>
      cases rs with
      | nil => simp at h
      | cons r rs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [linCombDot, List.map_cons, List.zipWith_cons_cons, xorList_cons]
        rw [ih rs h]
  exact hfold duals rows hlen

private theorem linCombDot_eq_zero_of_all_false (duals rows : List Nat) (e : Nat)
    (h : ∀ d ∈ duals, dotGF2 72 d e = false) :
    linCombDot duals rows e = 0 := by
  induction duals generalizing rows with
  | nil => rfl
  | cons d ds ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      have hd : dotGF2 72 d e = false := h d (List.mem_cons_self ..)
      have hds : ∀ d' ∈ ds, dotGF2 72 d' e = false := fun d' hm => h d' (List.mem_cons_of_mem d hm)
      simp [linCombDot, hd, ih rs hds]

/-- Full 72-bit reconstruction identity for the X-error sector on basis vector `1 <<< q`:
    `1 <<< q = (R_X · e) H_X_indep ⊕ (L_Z · e) L_X ⊕ (H_Z_indep · e) W_Z`. -/
def reconX (e : Nat) : Nat :=
  linCombDot rxDualRows hxIndepRows e ^^^
  linCombDot lzRows lxRows e ^^^
  linCombDot hzIndepRows wzCompRows e

/-- Full 72-bit reconstruction identity for the Z-error sector on basis vector `1 <<< q`:
    `1 <<< q = (R_Z · e) H_Z_indep ⊕ (L_X · e) L_Z ⊕ (H_X_indep · e) W_X`. -/
def reconZ (e : Nat) : Nat :=
  linCombDot rzDualRows hzIndepRows e ^^^
  linCombDot lxRows lzRows e ^^^
  linCombDot hxIndepRows wxCompRows e

theorem reconX_xor (e1 e2 : Nat) : reconX (e1 ^^^ e2) = reconX e1 ^^^ reconX e2 := by
  simp only [reconX, linCombDot_xor]
  simp [Nat.xor_comm, nat_xor_left_comm]

theorem reconZ_xor (e1 e2 : Nat) : reconZ (e1 ^^^ e2) = reconZ e1 ^^^ reconZ e2 := by
  simp only [reconZ, linCombDot_xor]
  simp [Nat.xor_comm, nat_xor_left_comm]

theorem reconX_zero : reconX 0 = 0 := by
  simp [reconX, linCombDot_zero]

theorem reconZ_zero : reconZ 0 = 0 := by
  simp [reconZ, linCombDot_zero]

/-- Fast basis-vector evaluation of `linCombDot` using `testBit q`. -/
def linCombBit (duals rows : List Nat) (q : Nat) : Nat :=
  match duals, rows with
  | d :: ds, r :: rs =>
    (if d.testBit q then r else 0) ^^^ linCombBit ds rs q
  | _, _ => 0

private theorem linCombDot_single (duals rows : List Nat) (q : Nat) (hq : q < 72) :
    linCombDot duals rows (1 <<< q) = linCombBit duals rows q := by
  induction duals generalizing rows with
  | nil => rfl
  | cons d ds ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      simp only [linCombDot, linCombBit, dotGF2_single_right 72 d q hq, ih rs]

def reconXBit (q : Nat) : Nat :=
  linCombBit rxDualRows hxIndepRows q ^^^
  linCombBit lzRows lxRows q ^^^
  linCombBit hzIndepRows wzCompRows q

def reconZBit (q : Nat) : Nat :=
  linCombBit rzDualRows hzIndepRows q ^^^
  linCombBit lxRows lzRows q ^^^
  linCombBit hxIndepRows wxCompRows q

private theorem reconX_basis : ∀ q < 72, reconX (1 <<< q) = 1 <<< q := by
  have h : allFin 72 (fun q => reconXBit q == (1 <<< q)) = true := by decide +kernel
  intro q hq
  unfold reconX
  rw [linCombDot_single _ _ q hq, linCombDot_single _ _ q hq, linCombDot_single _ _ q hq]
  exact beq_iff_eq.mp (allFin_sound 72 _ h q hq)

private theorem reconZ_basis : ∀ q < 72, reconZ (1 <<< q) = 1 <<< q := by
  have h : allFin 72 (fun q => reconZBit q == (1 <<< q)) = true := by decide +kernel
  intro q hq
  unfold reconZ
  rw [linCombDot_single _ _ q hq, linCombDot_single _ _ q hq, linCombDot_single _ _ q hq]
  exact beq_iff_eq.mp (allFin_sound 72 _ h q hq)

theorem nat_eq_xor_bits (w e : Nat) (he : e < 2 ^ w) :
    e = (List.range w).foldl (fun acc q => if e.testBit q then acc ^^^ (1 <<< q) else acc) 0 := by
  -- Prove by extensionality on bits
  have hstep : ∀ (k : Nat) (acc : Nat),
      ((List.range k).foldl (fun a q => if e.testBit q then a ^^^ (1 <<< q) else a) acc) =
      acc ^^^ ((List.range k).foldl (fun a q => if e.testBit q then a ^^^ (1 <<< q) else a) 0) := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih acc]
      cases e.testBit k <;> simp [Nat.xor_assoc]
  have hbit : ∀ (k i : Nat),
      ((List.range k).foldl (fun a q => if e.testBit q then a ^^^ (1 <<< q) else a) 0).testBit i =
      (decide (i < k) && e.testBit i) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hlt : i < k
      · cases hek : e.testBit k
        · simp [ih i, hlt, Nat.lt_succ_of_lt hlt]
        · simp only [↓reduceIte]
          rw [Nat.testBit_xor, ih i, Nat.testBit_shiftLeft]
          simp [hlt, Nat.lt_succ_of_lt hlt, Nat.not_le.mpr hlt]
      · by_cases heq : i = k
        · subst heq
          cases hek : e.testBit i
          · simp [ih i, Nat.lt_irrefl]
          · simp only [↓reduceIte]
            rw [Nat.testBit_xor, ih i, Nat.testBit_shiftLeft]
            simp [Nat.lt_irrefl, hek]
        · have hgt : ¬ i < k + 1 := by omega
          cases hek : e.testBit k
          · simp [ih i, hlt, hgt]
          · simp only [↓reduceIte]
            rw [Nat.testBit_xor, ih i, Nat.testBit_shiftLeft]
            have hsub : i - k ≠ 0 := by omega
            have htb : (1 : Nat).testBit (i - k) = false := by
              cases hm : i - k with
              | zero => exact absurd hm hsub
              | succ m => simp [Nat.testBit_succ]
            simp [hlt, hgt, htb]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hbit w i]
  by_cases hi : i < w
  · simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

private theorem linear_eq_id_of_basis (f : Nat → Nat)
    (h0 : f 0 = 0)
    (hxor : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hbasis : ∀ q < 72, f (1 <<< q) = 1 <<< q)
    (e : Nat) (he : e < 2 ^ 72) :
    f e = e := by
  have hfold : ∀ k ≤ 72,
      f ((List.range k).foldl (fun acc q => if e.testBit q then acc ^^^ (1 <<< q) else acc) 0) =
      (List.range k).foldl (fun acc q => if e.testBit q then acc ^^^ (1 <<< q) else acc) 0 := by
    intro k hk
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hk72 : k < 72 := hk
      have ih' := ih (Nat.le_of_lt hk72)
      cases e.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
      · simp only [↓reduceIte]; rw [hxor, ih', hbasis k hk72]
  have hrep := nat_eq_xor_bits 72 e he
  have h72 := hfold 72 (Nat.le_refl 72)
  rw [← hrep] at h72
  exact h72

theorem reconX_eq_id (e : Nat) (he : e < 2 ^ 72) : reconX e = e :=
  linear_eq_id_of_basis reconX reconX_zero reconX_xor reconX_basis e he

theorem reconZ_eq_id (e : Nat) (he : e < 2 ^ 72) : reconZ e = e :=
  linear_eq_id_of_basis reconZ reconZ_zero reconZ_xor reconZ_basis e he

/-- **Logical Completeness (X-error sector):**
    Any 72-bit X error `e` in `ker(H_Z)` with zero logical Z observables (`lzLogical e = 0`)
    lies in `rowspan(H_X)`. Thus `L_Z` detects EVERY nontrivial logical X operator. -/
theorem ker_hz_ker_lz_in_hxRowSpan (e : Nat) (he : e < 2 ^ 72)
    (h_hz : ∀ cz < 36, dotGF2 72 (hzRow cz) e = false)
    (h_lz : ∀ a < 12, dotGF2 72 (lzRow a) e = false) :
    InRowSpan hxIndepRows e := by
  have h1 : linCombDot lzRows lxRows e = 0 := by
    apply linCombDot_eq_zero_of_all_false
    intro d hd
    have ⟨a, ha, hget⟩ := List.mem_iff_getElem.mp hd
    have ha12 : a < 12 := by simpa [lzRows] using ha
    have : d = lzRow a := by
      rw [lzRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some, hget]
    rw [this]; exact h_lz a ha12
  have h2 : linCombDot hzIndepRows wzCompRows e = 0 := by
    apply linCombDot_eq_zero_of_all_false
    intro d hd
    simp only [hzIndepRows, List.mem_map] at hd
    rcases hd with ⟨cz, hcz_mem, rfl⟩
    have hcz36 : cz < 36 := by
      have hall : indepCheckIdxs.all (fun c => c < 36) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall cz hcz_mem)
    exact h_hz cz hcz36
  have hid := reconX_eq_id e he
  unfold reconX at hid
  rw [h1, h2, Nat.xor_zero, Nat.xor_zero] at hid
  rw [← hid]
  exact linCombDot_inRowSpan rxDualRows hxIndepRows rfl e

/-- **Logical Completeness (Z-error sector):**
    Any 72-bit Z error `e` in `ker(H_X)` with zero logical X observables (`lxLogical e = 0`)
    lies in `rowspan(H_Z)`. Thus `L_X` detects EVERY nontrivial logical Z operator. -/
theorem ker_hx_ker_lx_in_hzRowSpan (e : Nat) (he : e < 2 ^ 72)
    (h_hx : ∀ cx < 36, dotGF2 72 (hxRow cx) e = false)
    (h_lx : ∀ a < 12, dotGF2 72 (lxRow a) e = false) :
    InRowSpan hzIndepRows e := by
  have h1 : linCombDot lxRows lzRows e = 0 := by
    apply linCombDot_eq_zero_of_all_false
    intro d hd
    have ⟨a, ha, hget⟩ := List.mem_iff_getElem.mp hd
    have ha12 : a < 12 := by simpa [lxRows] using ha
    have : d = lxRow a := by
      rw [lxRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some, hget]
    rw [this]; exact h_lx a ha12
  have h2 : linCombDot hxIndepRows wxCompRows e = 0 := by
    apply linCombDot_eq_zero_of_all_false
    intro d hd
    simp only [hxIndepRows, List.mem_map] at hd
    rcases hd with ⟨cx, hcx_mem, rfl⟩
    have hcx36 : cx < 36 := by
      have hall : indepCheckIdxs.all (fun c => c < 36) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall cx hcx_mem)
    exact h_hx cx hcx36
  have hid := reconZ_eq_id e he
  unfold reconZ at hid
  rw [h1, h2, Nat.xor_zero, Nat.xor_zero] at hid
  rw [← hid]
  exact linCombDot_inRowSpan rzDualRows hzIndepRows rfl e

/-! ### Z_6 × Z_6 Torus Translation Symmetry -/

/-- Translate a data qubit index `q ∈ 0..71` by `(dx, dy)` on the 6×6 torus. -/
def transDataQubit (dx dy q : Nat) : Nat :=
  let b := q / 36
  let rem := q % 36
  let x := rem / 6
  let y := rem % 6
  36 * b + 6 * ((x + dx) % 6) + ((y + dy) % 6)

/-- Translate a check index `c ∈ 0..35` by `(dx, dy)` on the 6×6 torus. -/
def transCheckIdx (dx dy c : Nat) : Nat :=
  let x := c / 6
  let y := c % 6
  6 * ((x + dx) % 6) + ((y + dy) % 6)

/-- Translate a 72-bit data Pauli mask by `(dx, dy)`. -/
def transDataMask (dx dy e : Nat) : Nat :=
  (List.range 72).foldl (fun acc q =>
    if e.testBit q then acc ||| (1 <<< transDataQubit dx dy q) else acc) 0

/-- Translate a 36-bit check syndrome mask by `(dx, dy)`. -/
def transCheckMask (dx dy s : Nat) : Nat :=
  (List.range 36).foldl (fun acc c =>
    if s.testBit c then acc ||| (1 <<< transCheckIdx dx dy c) else acc) 0

theorem xNb_translate (dx dy c dir : Nat) (hc : c < 36) (hdir : dir < 6) :
    transDataQubit dx dy (xNb c dir) = xNb (transCheckIdx dx dy c) dir := by
  match dir with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [transDataQubit, transCheckIdx, xNb, dataIdx]
    omega
  | n + 6 => omega

theorem zNb_translate (dx dy c dir : Nat) (hc : c < 36) (hdir : dir < 6) :
    transDataQubit dx dy (zNb c dir) = zNb (transCheckIdx dx dy c) dir := by
  match dir with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [transDataQubit, transCheckIdx, zNb, dataIdx]
    omega
  | n + 6 => omega

end BB72CircuitDistance
'''
    out = ROOT / "BB72CircuitDistance" / "BB72Code.lean"
    out.write_text(code)
    print(f"Wrote {out} ({len(code)} bytes)")


if __name__ == "__main__":
    main()
