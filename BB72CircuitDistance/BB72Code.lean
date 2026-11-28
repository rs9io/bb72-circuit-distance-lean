/-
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
  [0xf3900c311243,
  0xe7300d35d1ec,
  0x88508d756e0a,
  0x6c00c77fc1e0,
  0x7bc088607e00,
  0xe5e080429d78,
  0xcfc08e79c4f0,
  0x462009251eb0,
  0x7bc00c333bb0,
  0xa3c0c9470180,
  0x7bc04b0c4800,
  0x82482400]

/-- Canonical 12 logical Z operators of BB72 (72-bit masks). -/
def lzRows : List Nat :=
  [0x634c0074c179d,
  0x7389085e66ea2,
  0xf2820c33994e4,
  0x1c7007840568,
  0x80cc041fbff30,
  0x408f04fffd6c0,
  0xe38004903ed80,
  0xa2c800e003b00,
  0xd2cf08afe5a00,
  0xd086089fe5c00,
  0xa081002003800,
  0x92400c0018000]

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
def indepCheckIdxs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31]

/-- Stabilizer-reconstruction dual rows `R_X` (30 rows) and syndrome-complement rows `W_Z` (30 rows). -/
def rxDualRows : List Nat :=
  [0x1020c4f7bc61,
  0x91cb0072dc257,
  0x73830462dd057,
  0x238a04f8fcb89,
  0x52cc0c419a7e2,
  0xa0cd0c3007f00,
  0x52030c5a5a02e,
  0xb1cb04d060bb0,
  0x33830c9ca4575,
  0xd24a083f5aae1,
  0x300d0c83646f5,
  0xe34d088645afa,
  0x71c00cc7a6168,
  0x32c1087d9f4f6,
  0xe38000347247c,
  0x4301001521c4f,
  0x4a2bc9e7,
  0x8fe79522,
  0x914d00055cf7e,
  0x30010c382401a,
  0xe3400463c1090,
  0x23cc048203e8e,
  0x830108ba0418e,
  0xd00008bf65dc1,
  0x614d0c3805b58,
  0x800108ba0411e,
  0xd3400463e1194,
  0xe34d085bc518c,
  0xa0810cd9c7d0a,
  0x430108ba0659e]

def wzCompRows : List Nat :=
  [0x7dc0830110000000,
  0x8b8230030e10000000,
  0x6000c00920000000,
  0x848010000200000000,
  0x1000400830000000,
  0xf0020000c10000000,
  0xf0020400410000000,
  0xf0020c00410000000,
  0x6000c00820000000,
  0x8000000000000000,
  0xc1020400c30000000,
  0xf0020000410000000,
  0x80020000000000000,
  0x80000000000000000,
  0x100000000000000000,
  0x200000000000000000,
  0xc40010000000000000,
  0x80030000000000000,
  0x8bebf0c20730000000,
  0x84e3d0c20b20000000,
  0x849e50410a30000000,
  0xf1ce0420420000000,
  0xf7de0820d00000000,
  0x8bfff0820f00000000,
  0xd1020400c30000000,
  0x1000400820000000,
  0xf0020000c30000000,
  0x2000c00820000000,
  0x840010000000000000,
  0xc0020000000000000]

/-- Stabilizer-reconstruction dual rows `R_Z` (30 rows) and syndrome-complement rows `W_X` (30 rows). -/
def rzDualRows : List Nat :=
  [0xbb10ca8ad225,
  0x55c044901e71,
  0xdb604b1c8187,
  0x5070883293c2,
  0x449089b6506d,
  0x22a0c4828183,
  0x62a003ecbfa7,
  0xe2a003ecbfa7,
  0xdb6085c4fdce,
  0x20904f1c6dc7,
  0xa550c937d06e,
  0x22a003ecbfa7,
  0xc14087ef3e27,
  0x4100876f3e24,
  0x8200c0020000,
  0x4104ed86c49,
  0x78c009f6a24c,
  0x816087af3e06,
  0xe06002bb6132,
  0x5280cc121ae7,
  0xcd10079cc944,
  0xd1d04104d439,
  0x98b00e0853a6,
  0xecd08e1acc54,
  0xe4704258eeca,
  0x44908ce1a507,
  0x22a0ce297b16,
  0xc9204f8d079c,
  0x70e080159ff4,
  0xe1c0cef353a0]

def wxCompRows : List Nat :=
  [0x969841000020000000,
  0x92082000000000000,
  0x124104000000000000,
  0xcb1608000a10000000,
  0x2410000400000000,
  0x4820000800000000,
  0xcf9440000a10000000,
  0x92080000400000000,
  0x124100000800000000,
  0x7dc600000110000000,
  0x100800000830000000,
  0x920800000000000000,
  0xb6d000000b00000000,
  0x102c00000c30000000,
  0x924000000800000000,
  0x590c00000a30000000,
  0x400000000,
  0x800000000,
  0x24c800000b20000000,
  0x100c00000c30000000,
  0x920000000800000000,
  0x794400000110000000,
  0x190c00000830000000,
  0x800000000000000000,
  0x20c800000b20000000,
  0x180c00000c30000000,
  0x820000000800000000,
  0x920800000020000000,
  0xcb4c00000130000000,
  0x590c00000830000000]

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
