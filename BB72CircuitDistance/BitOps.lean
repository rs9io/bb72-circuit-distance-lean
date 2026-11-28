/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
GF(2) bitwise operations, dot product, fast parity, and the generic dual-parity
exclusion theorem for circuit-level fault histories.
-/

namespace BB72CircuitDistance

theorem nat_xor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem nat_xor_cancel_left (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem bool_xor_left_comm (a b c : Bool) : xor a (xor b c) = xor b (xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- GF(2) inner product of the low `w` bits of `a` and `b`. -/
def dotGF2 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | w + 1, a, b => xor (dotGF2 w a b) (a.testBit w && b.testBit w)

/-- Parity of the low `w` bits of `x` (equals `dotGF2 w ((1 <<< w) - 1) x`). -/
def parityW : Nat → Nat → Bool
  | 0, _ => false
  | w + 1, x => xor (parityW w x) (x.testBit w)

theorem dotGF2_eq_parityW (w a b : Nat) : dotGF2 w a b = parityW w (a &&& b) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp [dotGF2, parityW, ih, Nat.testBit_and]

theorem dotGF2_zero_right (w a : Nat) : dotGF2 w a 0 = false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [dotGF2, ih]

theorem dotGF2_zero_left (w b : Nat) : dotGF2 w 0 b = false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [dotGF2, ih]

theorem dotGF2_comm (w a b : Nat) : dotGF2 w a b = dotGF2 w b a := by
  rw [dotGF2_eq_parityW, dotGF2_eq_parityW, Nat.and_comm]

theorem dotGF2_xor_right (w d a b : Nat) :
    dotGF2 w d (a ^^^ b) = xor (dotGF2 w d a) (dotGF2 w d b) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [dotGF2, ih, Nat.testBit_xor]
    cases dotGF2 w d a <;> cases dotGF2 w d b <;>
      cases d.testBit w <;> cases a.testBit w <;> cases b.testBit w <;> rfl

theorem dotGF2_xor_left (w a b d : Nat) :
    dotGF2 w (a ^^^ b) d = xor (dotGF2 w a d) (dotGF2 w b d) := by
  rw [dotGF2_comm, dotGF2_xor_right, dotGF2_comm w d a, dotGF2_comm w d b]

/-- Fold XOR over a list of `Nat`s. -/
def xorList (xs : List Nat) : Nat :=
  xs.foldl (· ^^^ ·) 0

theorem xorList_nil : xorList [] = 0 := rfl

theorem xorList_foldl_acc (acc : Nat) (xs : List Nat) :
    xs.foldl (· ^^^ ·) acc = acc ^^^ xorList xs := by
  induction xs generalizing acc with
  | nil => simp [xorList]
  | cons x xs ih =>
    simp only [List.foldl_cons, xorList]
    rw [ih, ih (acc := 0 ^^^ x)]
    simp [Nat.xor_assoc]

theorem xorList_cons (x : Nat) (xs : List Nat) :
    xorList (x :: xs) = x ^^^ xorList xs := by
  unfold xorList
  simp only [List.foldl_cons, Nat.zero_xor]
  exact xorList_foldl_acc x xs

theorem xorList_append (xs ys : List Nat) :
    xorList (xs ++ ys) = xorList xs ^^^ xorList ys := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs ih => simp [xorList_cons, ih, Nat.xor_assoc]

theorem dotGF2_xorList (w d : Nat) (xs : List Nat) :
    dotGF2 w d (xorList xs) = xs.foldl (fun acc x => xor acc (dotGF2 w d x)) false := by
  induction xs with
  | nil => simp [xorList, dotGF2_zero_right]
  | cons x xs ih =>
    rw [xorList_cons, dotGF2_xor_right, ih]
    simp only [List.foldl_cons, Bool.false_xor]
    suffices ∀ (b : Bool) (ys : List Nat),
        ys.foldl (fun acc y => xor acc (dotGF2 w d y)) b =
        xor b (ys.foldl (fun acc y => xor acc (dotGF2 w d y)) false) by
      exact (this (dotGF2 w d x) xs).symm
    intro b ys
    induction ys generalizing b with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ihy, ihy (b := dotGF2 w d y)]
      cases b <;> cases dotGF2 w d y <;> cases ys.foldl (fun acc y => xor acc (dotGF2 w d y)) false <;> rfl

/-- Single XOR-shift fold step (prevents term blowup during proofs). -/
@[inline] def foldXor (k x : Nat) : Nat := x ^^^ (x >>> k)

/-- Fast log-depth parity for 256-bit (or narrower) natural numbers:
    folds bits down to bit 0 using 8 XOR-shifts. -/
def parity256 (x : Nat) : Bool :=
  let x := foldXor 128 x
  let x := foldXor 64 x
  let x := foldXor 32 x
  let x := foldXor 16 x
  let x := foldXor 8 x
  let x := foldXor 4 x
  let x := foldXor 2 x
  let x := foldXor 1 x
  (x &&& 1) == 1

private theorem parityW_add (m n x : Nat) :
    parityW (m + n) x = xor (parityW m x) (parityW n (x >>> m)) := by
  induction n with
  | zero => simp [parityW]
  | succ n ih =>
    rw [← Nat.add_assoc, parityW, parityW, ih, Nat.testBit_shiftRight, Nat.add_comm m n]
    cases parityW m x <;> cases parityW n (x >>> m) <;> cases x.testBit (n + m) <;> rfl

private theorem parityW_xor (w a b : Nat) :
    parityW w (a ^^^ b) = xor (parityW w a) (parityW w b) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [parityW, ih, Nat.testBit_xor]
    cases parityW w a <;> cases parityW w b <;> cases a.testBit w <;> cases b.testBit w <;> rfl

private theorem parityW_fold_half (k x : Nat) :
    parityW (2 * k) x = parityW k (x ^^^ (x >>> k)) := by
  rw [Nat.two_mul, parityW_add, parityW_xor]

private theorem parityW_1_eq_mod2 (z : Nat) : parityW 1 z = ((z &&& 1) == 1) := by
  simp only [parityW, Bool.false_xor, Nat.testBit_zero, Nat.and_one_is_mod]
  have hz : z % 2 = 0 ∨ z % 2 = 1 := Nat.mod_two_eq_zero_or_one z
  rcases hz with h | h <;> simp [h]

private theorem parityW_eq_of_eq {m n : Nat} (h : m = n) (x : Nat) :
    parityW m x = parityW n x := by
  subst h; rfl

theorem parityW_256_eq_parity256 (x : Nat) :
    parityW 256 x = parity256 x := by
  unfold parity256
  calc
    parityW 256 x = parityW (2 * 128) x := parityW_eq_of_eq rfl x
    _ = parityW 128 (foldXor 128 x) := parityW_fold_half 128 x
    _ = parityW (2 * 64) (foldXor 128 x) := parityW_eq_of_eq rfl _
    _ = parityW 64 (foldXor 64 (foldXor 128 x)) := parityW_fold_half 64 _
    _ = parityW (2 * 32) _ := parityW_eq_of_eq rfl _
    _ = parityW 32 (foldXor 32 (foldXor 64 (foldXor 128 x))) := parityW_fold_half 32 _
    _ = parityW (2 * 16) _ := parityW_eq_of_eq rfl _
    _ = parityW 16 (foldXor 16 (foldXor 32 (foldXor 64 (foldXor 128 x)))) := parityW_fold_half 16 _
    _ = parityW (2 * 8) _ := parityW_eq_of_eq rfl _
    _ = parityW 8 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 (foldXor 128 x))))) := parityW_fold_half 8 _
    _ = parityW (2 * 4) _ := parityW_eq_of_eq rfl _
    _ = parityW 4 (foldXor 4 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 (foldXor 128 x)))))) := parityW_fold_half 4 _
    _ = parityW (2 * 2) _ := parityW_eq_of_eq rfl _
    _ = parityW 2 (foldXor 2 (foldXor 4 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 (foldXor 128 x))))))) := parityW_fold_half 2 _
    _ = parityW (2 * 1) _ := parityW_eq_of_eq rfl _
    _ = parityW 1 (foldXor 1 (foldXor 2 (foldXor 4 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 (foldXor 128 x)))))))) := parityW_fold_half 1 _
    _ = _ := parityW_1_eq_mod2 _

theorem dotGF2_256_eq_fast (a b : Nat) :
    dotGF2 256 a b = parity256 (a &&& b) := by
  rw [dotGF2_eq_parityW, parityW_256_eq_parity256]

/-- Fast log-depth parity for 128-bit (or narrower, e.g. 72-bit) natural numbers. -/
def parity128 (x : Nat) : Bool :=
  let x := foldXor 64 x
  let x := foldXor 32 x
  let x := foldXor 16 x
  let x := foldXor 8 x
  let x := foldXor 4 x
  let x := foldXor 2 x
  let x := foldXor 1 x
  (x &&& 1) == 1

theorem parityW_128_eq_parity128 (x : Nat) :
    parityW 128 x = parity128 x := by
  unfold parity128
  calc
    parityW 128 x = parityW (2 * 64) x := parityW_eq_of_eq rfl x
    _ = parityW 64 (foldXor 64 x) := parityW_fold_half 64 x
    _ = parityW (2 * 32) _ := parityW_eq_of_eq rfl _
    _ = parityW 32 (foldXor 32 (foldXor 64 x)) := parityW_fold_half 32 _
    _ = parityW (2 * 16) _ := parityW_eq_of_eq rfl _
    _ = parityW 16 (foldXor 16 (foldXor 32 (foldXor 64 x))) := parityW_fold_half 16 _
    _ = parityW (2 * 8) _ := parityW_eq_of_eq rfl _
    _ = parityW 8 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 x)))) := parityW_fold_half 8 _
    _ = parityW (2 * 4) _ := parityW_eq_of_eq rfl _
    _ = parityW 4 (foldXor 4 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 x))))) := parityW_fold_half 4 _
    _ = parityW (2 * 2) _ := parityW_eq_of_eq rfl _
    _ = parityW 2 (foldXor 2 (foldXor 4 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 x)))))) := parityW_fold_half 2 _
    _ = parityW (2 * 1) _ := parityW_eq_of_eq rfl _
    _ = parityW 1 (foldXor 1 (foldXor 2 (foldXor 4 (foldXor 8 (foldXor 16 (foldXor 32 (foldXor 64 x))))))) := parityW_fold_half 1 _
    _ = _ := parityW_1_eq_mod2 _

theorem dotGF2_128_eq_fast (a b : Nat) :
    dotGF2 128 a b = parity128 (a &&& b) := by
  rw [dotGF2_eq_parityW, parityW_128_eq_parity128]

/-- Fast log-depth parity for 512-bit natural numbers (used for R = 12 round certificates,
    where temporal syndromes span 468 bits). -/
def parity512 (x : Nat) : Bool :=
  parity256 (foldXor 256 x)

theorem parityW_512_eq_parity512 (x : Nat) :
    parityW 512 x = parity512 x := by
  unfold parity512
  calc
    parityW 512 x = parityW (2 * 256) x := parityW_eq_of_eq rfl x
    _ = parityW 256 (foldXor 256 x) := parityW_fold_half 256 x
    _ = parity256 (foldXor 256 x) := parityW_256_eq_parity256 _

theorem dotGF2_512_eq_fast (a b : Nat) :
    dotGF2 512 a b = parity512 (a &&& b) := by
  rw [dotGF2_eq_parityW, parityW_512_eq_parity512]

theorem dotGF2_eq_of_lt {w1 w2 a b : Nat} (hle : w1 ≤ w2) (ha : a < 2 ^ w1) :
    dotGF2 w1 a b = dotGF2 w2 a b := by
  induction w2 with
  | zero =>
    have : w1 = 0 := Nat.eq_zero_of_le_zero hle
    subst this; rfl
  | succ w2 ih =>
    by_cases heq : w1 = w2 + 1
    · subst heq; rfl
    · have hle' : w1 ≤ w2 := by omega
      rw [dotGF2, ← ih hle']
      have htb : a.testBit w2 = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle'))
      simp [htb]

theorem dotGF2_single_right (w d q : Nat) (hq : q < w) :
    dotGF2 w d (1 <<< q) = d.testBit q := by
  induction w with
  | zero => exact absurd hq (Nat.not_lt_zero q)
  | succ w ih =>
    simp only [dotGF2]
    by_cases hlt : q < w
    · rw [ih hlt]
      have htb : (1 <<< q).testBit w = false := by
        rw [Nat.testBit_shiftLeft]
        have hsub : w - q ≠ 0 := by omega
        cases hm : w - q with
        | zero => exact absurd hm hsub
        | succ t => simp [Nat.testBit_succ]
      simp [htb]
    · have heq : q = w := by omega
      subst heq
      have h0 : dotGF2 q d (1 <<< q) = false := by
        clear ih hlt hq
        have hgo : ∀ k ≤ q, dotGF2 k d (1 <<< q) = false := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [dotGF2, ihk (Nat.le_of_lt hk)]
            have htb : (1 <<< q).testBit k = false := by
              rw [Nat.testBit_shiftLeft]
              have : ¬ q ≤ k := by omega
              simp [this]
            simp [htb]
        exact hgo q (Nat.le_refl q)
      rw [h0]
      simp [Nat.testBit_shiftLeft]

/-- Fast dual-parity bucket guard: checks that every bucket is nonempty,
    `parity256 (v &&& dual)` is constant across each bucket, and the XOR of
    the per-bucket constants is `true` (odd). -/
def checkBucket (dual : Nat) (bucket : List Nat) : Option Bool :=
  match bucket with
  | [] => none
  | first :: rest =>
    let b := parity256 (first &&& dual)
    if rest.all (fun v => parity256 (v &&& dual) == b) then some b else none

def guards256 (dual : Nat) (groups : List (List Nat)) : Bool :=
  let rec go (acc : Bool) : List (List Nat) → Bool
    | [] => acc
    | g :: gs =>
      match checkBucket dual g with
      | none => false
      | some b => go (xor acc b) gs
  go false groups

theorem checkBucket_sound (dual : Nat) (bucket : List Nat) (b : Bool)
    (h : checkBucket dual bucket = some b) :
    ∀ v ∈ bucket, dotGF2 256 dual v = b := by
  cases bucket with
  | nil => simp [checkBucket] at h
  | cons first rest =>
    simp only [checkBucket] at h
    split at h
    · rename_i hall
      cases h
      intro v hv
      rw [dotGF2_256_eq_fast, Nat.and_comm]
      rcases List.mem_cons.mp hv with rfl | hv'
      · rfl
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall v hv')
    · cases h

/-- Choice of one element from each bucket in order. -/
inductive InBuckets : List Nat → List (List Nat) → Prop
  | nil : InBuckets [] []
  | cons {v : Nat} {g : List Nat} {vs : List Nat} {gs : List (List Nat)} :
      v ∈ g → InBuckets vs gs → InBuckets (v :: vs) (g :: gs)

private theorem guards256_go_sound (dual : Nat) :
    ∀ (acc : Bool) (groups : List (List Nat)) (choices : List Nat),
      guards256.go dual acc groups = true →
      InBuckets choices groups →
      xor acc (dotGF2 256 dual (xorList choices)) = true := by
  intro acc groups
  induction groups generalizing acc with
  | nil =>
    intro choices hgo hmem
    cases hmem
    simp [guards256.go] at hgo
    simp [xorList, dotGF2_zero_right, hgo]
  | cons g gs ih =>
    intro choices hgo hmem
    cases hmem with
    | cons hv hrest =>
      rename_i v vs
      simp only [guards256.go] at hgo
      cases hcb : checkBucket dual g with
      | none => simp [hcb] at hgo
      | some b =>
        simp only [hcb] at hgo
        have hvb : dotGF2 256 dual v = b := checkBucket_sound dual g b hcb v hv
        have hrec := ih (xor acc b) vs hgo hrest
        rw [xorList_cons, dotGF2_xor_right, hvb]
        rw [← Bool.xor_assoc]
        exact hrec

/-- Generic Dual-Parity Exclusion Theorem:
    If `guards256 dual groups = true`, then NO choice of one temporal vector
    `v_i ∈ groups[i]` from each bucket can XOR to `0`. -/
theorem guards256_excludes_zero (dual : Nat) (groups : List (List Nat))
    (hguard : guards256 dual groups = true)
    (choices : List Nat)
    (hmem : InBuckets choices groups) :
    xorList choices ≠ 0 := by
  intro hzero
  have h1 := guards256_go_sound dual false groups choices hguard hmem
  rw [hzero, dotGF2_zero_right] at h1
  cases h1

/-- Five-bucket specialization of `guards256_excludes_zero`. -/
theorem guards256_excludes_five (dual : Nat) (g1 g2 g3 g4 g5 : List Nat)
    (hguard : guards256 dual [g1, g2, g3, g4, g5] = true)
    {t1 t2 t3 t4 t5 : Nat}
    (h1 : t1 ∈ g1) (h2 : t2 ∈ g2) (h3 : t3 ∈ g3) (h4 : t4 ∈ g4) (h5 : t5 ∈ g5) :
    t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0 := by
  have hne := guards256_excludes_zero dual [g1, g2, g3, g4, g5] hguard [t1, t2, t3, t4, t5]
    (InBuckets.cons h1 (InBuckets.cons h2 (InBuckets.cons h3
      (InBuckets.cons h4 (InBuckets.cons h5 InBuckets.nil)))))
  intro heq
  apply hne
  simp only [xorList_cons, xorList_nil, Nat.xor_zero]
  rw [← Nat.xor_assoc, ← Nat.xor_assoc, ← Nat.xor_assoc]
  exact heq

/-- Three-bucket specialization of `guards256_excludes_zero`. -/
theorem guards256_excludes_three (dual : Nat) (g1 g2 g3 : List Nat)
    (hguard : guards256 dual [g1, g2, g3] = true)
    {t1 t2 t3 : Nat}
    (h1 : t1 ∈ g1) (h2 : t2 ∈ g2) (h3 : t3 ∈ g3) :
    t1 ^^^ t2 ^^^ t3 ≠ 0 := by
  have hne := guards256_excludes_zero dual [g1, g2, g3] hguard [t1, t2, t3]
    (InBuckets.cons h1 (InBuckets.cons h2 (InBuckets.cons h3 InBuckets.nil)))
  intro heq
  apply hne
  simp only [xorList_cons, xorList_nil, Nat.xor_zero]
  rw [← Nat.xor_assoc]
  exact heq

/-- Four-bucket specialization of `guards256_excludes_zero`. -/
theorem guards256_excludes_four (dual : Nat) (g1 g2 g3 g4 : List Nat)
    (hguard : guards256 dual [g1, g2, g3, g4] = true)
    {t1 t2 t3 t4 : Nat}
    (h1 : t1 ∈ g1) (h2 : t2 ∈ g2) (h3 : t3 ∈ g3) (h4 : t4 ∈ g4) :
    t1 ^^^ t2 ^^^ t3 ^^^ t4 ≠ 0 := by
  have hne := guards256_excludes_zero dual [g1, g2, g3, g4] hguard [t1, t2, t3, t4]
    (InBuckets.cons h1 (InBuckets.cons h2 (InBuckets.cons h3
      (InBuckets.cons h4 InBuckets.nil))))
  intro heq
  apply hne
  simp only [xorList_cons, xorList_nil, Nat.xor_zero]
  rw [← Nat.xor_assoc, ← Nat.xor_assoc]
  exact heq

/-- 512-bit dual-parity bucket guard (for multi-round `R = 12` circuits with 468 temporal bits). -/
def checkBucket512 (dual : Nat) (bucket : List Nat) : Option Bool :=
  match bucket with
  | [] => none
  | first :: rest =>
    let b := parity512 (first &&& dual)
    if rest.all (fun v => parity512 (v &&& dual) == b) then some b else none

def guards512 (dual : Nat) (groups : List (List Nat)) : Bool :=
  let rec go (acc : Bool) : List (List Nat) → Bool
    | [] => acc
    | g :: gs =>
      match checkBucket512 dual g with
      | none => false
      | some b => go (xor acc b) gs
  go false groups

theorem checkBucket512_sound (dual : Nat) (bucket : List Nat) (b : Bool)
    (h : checkBucket512 dual bucket = some b) :
    ∀ v ∈ bucket, dotGF2 512 dual v = b := by
  cases bucket with
  | nil => simp [checkBucket512] at h
  | cons first rest =>
    simp only [checkBucket512] at h
    split at h
    · rename_i hall
      cases h
      intro v hv
      rw [dotGF2_512_eq_fast, Nat.and_comm]
      rcases List.mem_cons.mp hv with rfl | hv'
      · rfl
      · exact beq_iff_eq.mp (List.all_eq_true.mp hall v hv')
    · cases h

private theorem guards512_go_sound (dual : Nat) :
    ∀ (acc : Bool) (groups : List (List Nat)) (choices : List Nat),
      guards512.go dual acc groups = true →
      InBuckets choices groups →
      xor acc (dotGF2 512 dual (xorList choices)) = true := by
  intro acc groups
  induction groups generalizing acc with
  | nil =>
    intro choices hgo hmem
    cases hmem
    simp [guards512.go] at hgo
    simp [xorList, dotGF2_zero_right, hgo]
  | cons g gs ih =>
    intro choices hgo hmem
    cases hmem with
    | cons hv hrest =>
      rename_i v vs
      simp only [guards512.go] at hgo
      cases hcb : checkBucket512 dual g with
      | none => simp [hcb] at hgo
      | some b =>
        simp only [hcb] at hgo
        have hvb : dotGF2 512 dual v = b := checkBucket512_sound dual g b hcb v hv
        have hrec := ih (xor acc b) vs hgo hrest
        rw [xorList_cons, dotGF2_xor_right, hvb]
        rw [← Bool.xor_assoc]
        exact hrec

theorem guards512_excludes_zero (dual : Nat) (groups : List (List Nat))
    (hguard : guards512 dual groups = true)
    (choices : List Nat)
    (hmem : InBuckets choices groups) :
    xorList choices ≠ 0 := by
  intro hzero
  have h1 := guards512_go_sound dual false groups choices hguard hmem
  rw [hzero, dotGF2_zero_right] at h1
  cases h1

theorem guards512_excludes_five (dual : Nat) (g1 g2 g3 g4 g5 : List Nat)
    (hguard : guards512 dual [g1, g2, g3, g4, g5] = true)
    {t1 t2 t3 t4 t5 : Nat}
    (h1 : t1 ∈ g1) (h2 : t2 ∈ g2) (h3 : t3 ∈ g3) (h4 : t4 ∈ g4) (h5 : t5 ∈ g5) :
    t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0 := by
  have hne := guards512_excludes_zero dual [g1, g2, g3, g4, g5] hguard [t1, t2, t3, t4, t5]
    (InBuckets.cons h1 (InBuckets.cons h2 (InBuckets.cons h3
      (InBuckets.cons h4 (InBuckets.cons h5 InBuckets.nil)))))
  intro heq
  apply hne
  simp only [xorList_cons, xorList_nil, Nat.xor_zero]
  rw [← Nat.xor_assoc, ← Nat.xor_assoc, ← Nat.xor_assoc]
  exact heq

end BB72CircuitDistance
