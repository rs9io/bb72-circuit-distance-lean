/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Generic, reusable kernel-checked completeness engine for CSS circuit-level
distance >= 6:
  1. Single-pass backward catalogue binding (`bwdCheckCatalogue`) directly from
     the physical circuit DSL (`Circuit.lean`) — zero external signature axioms.
  2. Pure functional 4096-bucket 16-way radix trie (`Trie12`) for O(1) kernel
     lookups of coarse keys and weight <= 2 pair syndromes.
  3. Weight <= 4 coarse exclusion via functional syndrome-to-observable uniqueness.
  4. Z_6 x Z_6 torus translation symmetry reduction on the 180-bucket quotient
     (reduces 955,860 triples to 34,835 orbit-representative triples).
  5. Complete weight-5 orbit-representative triple enumeration paired with
     kernel-checked dual-parity temporal exclusion (`guards256_excludes_five`).
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit

namespace BB72CircuitDistance

/-! ### Parameterized Signature Decomposition: `nTemp`-bit Temporal + 48-bit Coarse -/

/-- Low `nTemp` bits: raw check measurements from cycles `0 .. R` (`nTemp = 36 * (R + 1)`). -/
@[inline] def tempPartR (nTemp : Nat) (s : Nat) : Nat := s &&& ((1 <<< nTemp) - 1)

/-- High 48 bits (`s >>> nTemp`): bits 0..35 are final-cycle syndrome,
    bits 36..47 are the 12 logical observables. -/
@[inline] def coarsePartR (nTemp : Nat) (s : Nat) : Nat := s >>> nTemp

/-- Default 6-round (`nTemp = 252`) temporal and coarse projections. -/
abbrev tempPart (s : Nat) : Nat := tempPartR 252 s
abbrev coarsePart (s : Nat) : Nat := coarsePartR 252 s

/-- Low 36 bits of a 48-bit coarse signature: terminal syndrome. -/
@[inline] def synPart (c : Nat) : Nat := c &&& ((1 <<< 36) - 1)

/-- High 12 bits of a 48-bit coarse signature: 12 logical observables. -/
@[inline] def obsPart (c : Nat) : Nat := c >>> 36

theorem tempPartR_zero (nTemp : Nat) : tempPartR nTemp 0 = 0 := by unfold tempPartR; simp
theorem coarsePartR_zero (nTemp : Nat) : coarsePartR nTemp 0 = 0 := by unfold coarsePartR; simp
theorem tempPart_zero : tempPart 0 = 0 := rfl
theorem coarsePart_zero : coarsePart 0 = 0 := rfl
theorem synPart_zero : synPart 0 = 0 := rfl
theorem obsPart_zero : obsPart 0 = 0 := rfl

theorem tempPartR_xor (nTemp a b : Nat) : tempPartR nTemp (a ^^^ b) = tempPartR nTemp a ^^^ tempPartR nTemp b := by
  unfold tempPartR
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases ((1 <<< nTemp) - 1).testBit i <;> simp

theorem coarsePartR_xor (nTemp a b : Nat) : coarsePartR nTemp (a ^^^ b) = coarsePartR nTemp a ^^^ coarsePartR nTemp b := by
  unfold coarsePartR
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem tempPart_xor (a b : Nat) : tempPart (a ^^^ b) = tempPart a ^^^ tempPart b := tempPartR_xor 252 a b
theorem coarsePart_xor (a b : Nat) : coarsePart (a ^^^ b) = coarsePart a ^^^ coarsePart b := coarsePartR_xor 252 a b

theorem synPart_xor (a b : Nat) : synPart (a ^^^ b) = synPart a ^^^ synPart b := by
  unfold synPart
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases ((1 <<< 36) - 1).testBit i <;> simp

theorem obsPart_xor (a b : Nat) : obsPart (a ^^^ b) = obsPart a ^^^ obsPart b := by
  unfold obsPart
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem tempPartR_xorList (nTemp : Nat) (xs : List Nat) :
    tempPartR nTemp (xorList xs) = xorList (xs.map (tempPartR nTemp)) := by
  induction xs with
  | nil => exact tempPartR_zero nTemp
  | cons x xs ih => simp [xorList_cons, tempPartR_xor, ih]

theorem coarsePartR_xorList (nTemp : Nat) (xs : List Nat) :
    coarsePartR nTemp (xorList xs) = xorList (xs.map (coarsePartR nTemp)) := by
  induction xs with
  | nil => exact coarsePartR_zero nTemp
  | cons x xs ih => simp [xorList_cons, coarsePartR_xor, ih]

theorem tempPart_xorList (xs : List Nat) : tempPart (xorList xs) = xorList (xs.map tempPart) :=
  tempPartR_xorList 252 xs
theorem coarsePart_xorList (xs : List Nat) : coarsePart (xorList xs) = xorList (xs.map coarsePart) :=
  coarsePartR_xorList 252 xs

theorem synPart_xorList (xs : List Nat) :
    synPart (xorList xs) = xorList (xs.map synPart) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [xorList_cons, synPart_xor, ih]

theorem obsPart_xorList (xs : List Nat) :
    obsPart (xorList xs) = xorList (xs.map obsPart) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [xorList_cons, obsPart_xor, ih]

private theorem nat_xor_eq_zero_iff {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hb : (a ^^^ b).testBit i = false := by rw [h]; exact Nat.zero_testBit i
  rw [Nat.testBit_xor] at hb
  cases ha : a.testBit i <;> cases hbb : b.testBit i <;> simp [ha, hbb] at hb ⊢

/-- For a packed signature `s = packSigR (nTemp + 36) sec st rec`,
    `rec = 0` implies BOTH `tempPartR nTemp s = 0` and `synPart (coarsePartR nTemp s) = 0`. -/
theorem packSigR_raw_zero (nTemp : Nat) (sec : Sector) (st rec : Nat) (_hrec : rec < 2 ^ (nTemp + 36)) :
    rec = 0 →
    tempPartR nTemp (packSigR (nTemp + 36) sec st rec) = 0 ∧
    synPart (coarsePartR nTemp (packSigR (nTemp + 36) sec st rec)) = 0 := by
  intro hr
  subst hr
  have hT : (1 : Nat) <<< nTemp = 2 ^ nTemp := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h36 : (1 : Nat) <<< 36 = 2 ^ 36 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  unfold packSigR tempPartR coarsePartR synPart
  dsimp only
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [hT]
    simp only [Nat.zero_and, Nat.zero_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : i < nTemp
    · have hlt : ¬ nTemp + 36 ≤ i := by omega
      simp [hi, hlt]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [h36]
    simp only [Nat.zero_and, Nat.zero_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : i < 36
    · have hlt : ¬ nTemp + 36 ≤ nTemp + i := by omega
      simp [hi, hlt]
    · simp [hi]

theorem packSigR_obs (nTemp : Nat) (sec : Sector) (st rec : Nat) :
    obsPart (coarsePartR nTemp (packSigR (nTemp + 36) sec st rec)) =
    match sec with | .X => lzLogical st | .Z => lxLogical st := by
  have hD : (1 : Nat) <<< (nTemp + 36) = 2 ^ (nTemp + 36) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  unfold packSigR coarsePartR obsPart
  dsimp only
  apply Nat.eq_of_testBit_eq; intro i
  rw [hD]
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft]
  have h1 : ¬ (nTemp + (36 + i) < nTemp + 36) := by omega
  have h2 : nTemp + 36 ≤ nTemp + (36 + i) := by omega
  have h3 : nTemp + (36 + i) - (nTemp + 36) = i := by omega
  simp [h1, h2, h3]
  cases sec <;> rfl

theorem packSig_raw_zero (sec : Sector) (st rec : Nat) (hrec : rec < 2 ^ 288) :
    rec = 0 → tempPart (packSig sec st rec) = 0 ∧ synPart (coarsePart (packSig sec st rec)) = 0 :=
  packSigR_raw_zero 252 sec st rec hrec

theorem packSig_obs (sec : Sector) (st rec : Nat) :
    obsPart (coarsePart (packSig sec st rec)) =
    match sec with | .X => lzLogical st | .Z => lxLogical st :=
  packSigR_obs 252 sec st rec

/-! ### Fast O(1) Kernel Containers: `Vec180` and 4096-Bucket `Trie12` -/

/-- 192-slot fixed vector (12 blocks of 16) for O(1) kernel indexing of 180 coarse keys/buckets. -/
structure Vec180 (α : Type) where
  b0 : Vec16 α
  b1 : Vec16 α
  b2 : Vec16 α
  b3 : Vec16 α
  b4 : Vec16 α
  b5 : Vec16 α
  b6 : Vec16 α
  b7 : Vec16 α
  b8 : Vec16 α
  b9 : Vec16 α
  b10 : Vec16 α
  b11 : Vec16 α

def Vec180.get {α : Type} (v : Vec180 α) (i : Nat) : α :=
  let hi := i >>> 4
  let lo := i &&& 15
  match hi with
  | 0 => v.b0.get lo | 1 => v.b1.get lo | 2 => v.b2.get lo | 3 => v.b3.get lo
  | 4 => v.b4.get lo | 5 => v.b5.get lo | 6 => v.b6.get lo | 7 => v.b7.get lo
  | 8 => v.b8.get lo | 9 => v.b9.get lo | 10 => v.b10.get lo | _ => v.b11.get lo

/-- 4096-bucket depth-3 16-way radix trie (`16^3 = 4096` leaves) for O(1) kernel lookups. -/
abbrev Trie12 (α : Type) := Vec16 (Vec16 (Vec16 α))

@[inline] def Trie12.get {α : Type} (t : Trie12 α) (h : Nat) : α :=
  Vec16.get (Vec16.get (Vec16.get t ((h >>> 8) &&& 15)) ((h >>> 4) &&& 15)) (h &&& 15)

/-- Fast 12-bit multiplicative hash for 36-bit syndromes and 48-bit coarse keys. -/
@[inline] def hash12 (x : Nat) : Nat :=
  ((x * 2654435769) >>> 24) &&& 4095

/-- Pure lookup in a `KeyTrie`: maps a 48-bit coarse key to its index `i < 180`. -/
abbrev KeyTrie := Trie12 (List (Nat × Nat))

def KeyTrie.lookup (t : KeyTrie) (k : Nat) : Option Nat :=
  let rec go : List (Nat × Nat) → Option Nat
    | [] => none
    | (key, idx) :: rest => if key == k then some idx else go rest
  go (t.get (hash12 k))

/-- Pure lookup in a `PairTrie`: maps a 36-bit syndrome to `(obs, pairs)` where
    `pairs` lists all `(i, j)` with `i < j < 180` whose syndrome XOR equals `s`. -/
abbrev PairEntry := Nat × Nat × List (Nat × Nat)
abbrev PairTrie := Trie12 (List PairEntry)

def PairTrie.lookup (t : PairTrie) (s : Nat) : Option (Nat × List (Nat × Nat)) :=
  let rec go : List PairEntry → Option (Nat × List (Nat × Nat))
    | [] => none
    | (syn, obs, ps) :: rest => if syn == s then some (obs, ps) else go rest
  go (t.get (hash12 s))

/-! ### Single-Pass Backward Catalogue Binding (`bwdCheckCatalogueR`) -/

/-- Check that a single `(nTemp + 48)`-bit signature `sig` either has `coarsePartR nTemp sig = 0`
    or maps into `(keys.get i, buckets.get i)` for some `i < 180`. -/
def sigInCatalogueR (nTemp : Nat) (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie) (sig : Nat) : Bool :=
  let c := coarsePartR nTemp sig
  if c == 0 then true
  else
    match kt.lookup c with
    | none => false
    | some i =>
      (i < 180) && (keys.get i == c) && (buckets.get i).contains (tempPartR nTemp sig)

abbrev sigInCatalogue := sigInCatalogueR 252

theorem sigInCatalogueR_sound (nTemp : Nat) (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (sig : Nat) (h : sigInCatalogueR nTemp keys buckets kt sig = true) :
    coarsePartR nTemp sig = 0 ∨ ∃ i < 180, coarsePartR nTemp sig = keys.get i ∧ tempPartR nTemp sig ∈ buckets.get i := by
  unfold sigInCatalogueR at h
  by_cases hc : coarsePartR nTemp sig == 0
  · exact Or.inl (beq_iff_eq.mp hc)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases hlu : kt.lookup (coarsePartR nTemp sig) with
    | none => simp [hlu] at h
    | some i =>
      simp only [hlu, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      refine Or.inr ⟨i, h.1.1, h.1.2.symm, List.elem_iff.mp h.2⟩

/-- Check all admissible sector fault signatures of a single operation `op` against
    the catalogue, using O(1) sensitivity reads (`S.get q` and `S.get q1 ^^^ S.get q2`). -/
def checkOpSiteR (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (op : Op) (S : Vec144 Nat) : Bool :=
  match op with
  | .cnot ctrl tgt true =>
    let s1 := S.get ctrl
    let s2 := S.get tgt
    sigInCatalogueR nTemp keys buckets kt s1 &&
    sigInCatalogueR nTemp keys buckets kt s2 &&
    sigInCatalogueR nTemp keys buckets kt (s1 ^^^ s2)
  | .idle q true =>
    sigInCatalogueR nTemp keys buckets kt (S.get q)
  | .prepX j true =>
    match sec with
    | .Z => sigInCatalogueR nTemp keys buckets kt (S.get (xAncWire j))
    | .X => true
  | .measX j _ true =>
    match sec with
    | .Z => sigInCatalogueR nTemp keys buckets kt (S.get (xAncWire j))
    | .X => true
  | .prepZ j true =>
    match sec with
    | .X => sigInCatalogueR nTemp keys buckets kt (S.get (zAncWire j))
    | .Z => true
  | .measZ j _ true =>
    match sec with
    | .X => sigInCatalogueR nTemp keys buckets kt (S.get (zAncWire j))
    | .Z => true
  | _ => true

/-- Single-pass backward catalogue verifier over an entire circuit `ops`.
    Returns `(bwdSens sec ops S, ok)`. -/
def bwdCheckAuxR (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie) :
    List Op → Vec144 Nat → Vec144 Nat × Bool
  | [], S => (S, true)
  | op :: ops, S =>
    let (S_after, ok_rest) := bwdCheckAuxR nTemp sec keys buckets kt ops S
    let S_before := stepBwd sec op S_after
    let S_site := if opFaultBefore op then S_before else S_after
    let ok_here := checkOpSiteR nTemp sec keys buckets kt op S_site
    (S_before, ok_here && ok_rest)

/-- Force `Vec144` and its 9 `Vec16` constructors to WHNF (prevents kernel call-by-name
    thunk buildup across noiseless cycles). -/
@[inline] def forceVec144 {α : Type} (v : Vec144 α) : Vec144 α :=
  match v with
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =>
    match b0, b1, b2, b3, b4, b5, b6, b7, b8 with
    | ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩

private theorem forceVec144_eq {α : Type} (v : Vec144 α) : forceVec144 v = v := by
  cases v with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 =>
    cases b0; cases b1; cases b2; cases b3; cases b4; cases b5; cases b6; cases b7; cases b8
    rfl

/-- Strict tail-recursive backward catalogue verifier over `ops.reverse`. -/
def bwdCheckRevR (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie) :
    List Op → Vec144 Nat → Vec144 Nat × Bool
  | [], S => (S, true)
  | op :: rest, S =>
    match forceVec144 (stepBwd sec op S) with
    | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ =>
      let S_before : Vec144 Nat := ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
      let S_site := if opFaultBefore op then S_before else S
      match checkOpSiteR nTemp sec keys buckets kt op S_site with
      | true => bwdCheckRevR nTemp sec keys buckets kt rest S_before
      | false => (S_before, false)

private theorem bwdCheckRevR_cons (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (kt : KeyTrie) (op : Op) (rest : List Op) (S : Vec144 Nat) :
    bwdCheckRevR nTemp sec keys buckets kt (op :: rest) S =
    let S_before := stepBwd sec op S
    let S_site := if opFaultBefore op then S_before else S
    if checkOpSiteR nTemp sec keys buckets kt op S_site then
      bwdCheckRevR nTemp sec keys buckets kt rest S_before
    else (S_before, false) := by
  rw [bwdCheckRevR, forceVec144_eq]
  cases stepBwd sec op S
  dsimp only
  cases checkOpSiteR nTemp sec keys buckets kt op _ <;> simp

private theorem bwdCheckRevR_append_true (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (kt : KeyTrie) (xs ys : List Op) (S : Vec144 Nat)
    (h : (bwdCheckRevR nTemp sec keys buckets kt (xs ++ ys) S).2 = true) :
    (bwdCheckRevR nTemp sec keys buckets kt xs S).2 = true ∧
    bwdCheckRevR nTemp sec keys buckets kt ys (bwdCheckRevR nTemp sec keys buckets kt xs S).1 =
      bwdCheckRevR nTemp sec keys buckets kt (xs ++ ys) S := by
  induction xs generalizing S with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.cons_append, bwdCheckRevR_cons] at h ⊢
    rw [bwdCheckRevR_cons]
    cases hc : checkOpSiteR nTemp sec keys buckets kt x (if opFaultBefore x then stepBwd sec x S else S)
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h ⊢
      exact ih _ h

private theorem bwdCheckRevR_sound (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (kt : KeyTrie) (ops : List Op) (S : Vec144 Nat)
    (h : (bwdCheckRevR nTemp sec keys buckets kt ops.reverse S).2 = true) :
    bwdCheckRevR nTemp sec keys buckets kt ops.reverse S = bwdCheckAuxR nTemp sec keys buckets kt ops S := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.reverse_cons] at h ⊢
    obtain ⟨h1, h2⟩ := bwdCheckRevR_append_true nTemp sec keys buckets kt ops.reverse [op] S h
    have hih := ih h1
    rw [← h2, hih] at h ⊢
    rw [bwdCheckRevR_cons] at h ⊢
    have hok_rest : (bwdCheckAuxR nTemp sec keys buckets kt ops S).2 = true := by rw [← hih]; exact h1
    cases hc : checkOpSiteR nTemp sec keys buckets kt op
        (if opFaultBefore op then stepBwd sec op (bwdCheckAuxR nTemp sec keys buckets kt ops S).1
         else (bwdCheckAuxR nTemp sec keys buckets kt ops S).1)
    · simp [hc] at h
    · simp only [hc, ↓reduceIte, bwdCheckRevR, bwdCheckAuxR, hok_rest, Bool.and_true]

def bwdCheckCatalogueR (nTemp : Nat) (sec : Sector) (ops : List Op) (keys : Vec180 Nat)
    (buckets : Vec180 (List Nat)) (kt : KeyTrie) : Bool :=
  (bwdCheckRevR nTemp sec keys buckets kt ops.reverse (initSensR (nTemp + 36) sec)).2

abbrev bwdCheckCatalogue (sec : Sector) (ops : List Op) (keys : Vec180 Nat)
    (buckets : Vec180 (List Nat)) (kt : KeyTrie) : Bool :=
  bwdCheckCatalogueR 252 sec ops keys buckets kt

private theorem bwdCheckCatalogueR_sound_aux (nTemp : Nat) (sec : Sector) (ops : List Op) (keys : Vec180 Nat)
    (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (h : bwdCheckCatalogueR nTemp sec ops keys buckets kt = true) :
    (bwdCheckAuxR nTemp sec keys buckets kt ops (initSensR (nTemp + 36) sec)).2 = true := by
  unfold bwdCheckCatalogueR at h
  rw [← bwdCheckRevR_sound nTemp sec keys buckets kt ops (initSensR (nTemp + 36) sec) h]
  exact h

/-- O(L) elementwise bucket-map equality checker (avoids O(L²) `List.contains` in symmetry checks). -/
def listMapEq (f : Nat → Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => if f x == y then listMapEq f xs ys else false
  | _, _ => false

theorem listMapEq_mem (f : Nat → Nat) (xs ys : List Nat) (h : listMapEq f xs ys = true) :
    ∀ t ∈ xs, f t ∈ ys := by
  induction xs generalizing ys with
  | nil => intro _ ht; cases ht
  | cons x xs ih =>
    cases ys with
    | nil => simp [listMapEq] at h
    | cons y ys =>
      unfold listMapEq at h
      cases hxy : (f x == y)
      · simp [hxy] at h
      · simp only [hxy, ↓reduceIte] at h
        intro t ht
        cases ht with
        | head => rw [beq_iff_eq.mp hxy]; exact List.mem_cons_self ..
        | tail _ hmem => exact List.mem_cons_of_mem y (ih ys h t hmem)

private theorem bwdCheckAuxR_fst (nTemp : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (kt : KeyTrie) (ops : List Op) (S : Vec144 Nat) :
    (bwdCheckAuxR nTemp sec keys buckets kt ops S).1 = bwdSens sec ops S := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [bwdCheckAuxR, bwdSens, ih]

private theorem checkOpSiteR_sound (nTemp nDet : Nat) (sec : Sector) (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (kt : KeyTrie) (op : Op) (hwf : op.wfR nDet) (S : Vec144 Nat) (f : PhysFault)
    (hok : checkOpSiteR nTemp sec keys buckets kt op S = true) :
    let sig := evalSens S (opFaultMask sec op f)
    coarsePartR nTemp sig = 0 ∨ ∃ i < 180, coarsePartR nTemp sig = keys.get i ∧ tempPartR nTemp sig ∈ buckets.get i := by
  intro sig
  cases op with
  | cnot ctrl tgt noisy =>
    cases noisy
    · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
    · cases f with
      | none | single _ => simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
      | pair p1 p2 =>
        rcases hwf with ⟨hctrl, htgt, _⟩
        simp only [checkOpSiteR, Bool.and_eq_true] at hok
        rcases hok with ⟨⟨h1, h2⟩, h12⟩
        simp only [sig, opFaultMask]
        cases p1.sectorBit sec <;> cases p2.sectorBit sec
        · simp [evalSens_zero, coarsePartR_zero]
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, evalSens_single S tgt htgt]
          exact sigInCatalogueR_sound nTemp keys buckets kt _ h2
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero, evalSens_single S ctrl hctrl]
          exact sigInCatalogueR_sound nTemp keys buckets kt _ h1
        · simp only [↓reduceIte, evalSens_xor, evalSens_single S ctrl hctrl, evalSens_single S tgt htgt]
          exact sigInCatalogueR_sound nTemp keys buckets kt _ h12
  | idle q noisy =>
    cases noisy
    · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
    · cases f with
      | none | pair _ _ => simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
      | single p =>
        simp only [checkOpSiteR] at hok
        simp only [sig, opFaultMask]
        cases p.sectorBit sec
        · simp [evalSens_zero, coarsePartR_zero]
        · simp only [↓reduceIte, evalSens_single S q hwf]
          exact sigInCatalogueR_sound nTemp keys buckets kt _ hok
  | prepX j noisy =>
    simp only [Op.wfR] at hwf
    cases noisy
    · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
    · cases f with
      | none | pair _ _ => simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
      | single p =>
        cases sec
        · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
        · have hj : xAncWire j < 144 := by simp [xAncWire]; omega
          simp only [checkOpSiteR] at hok
          simp only [sig, opFaultMask]
          cases p.zBit
          · simp [evalSens_zero, coarsePartR_zero]
          · simp only [↓reduceIte, evalSens_single S _ hj]
            exact sigInCatalogueR_sound nTemp keys buckets kt _ hok
  | measX j bit noisy =>
    simp only [Op.wfR] at hwf
    cases noisy
    · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
    · cases f with
      | none | pair _ _ => simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
      | single p =>
        cases sec
        · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
        · have hj : xAncWire j < 144 := by simp [xAncWire]; omega
          simp only [checkOpSiteR] at hok
          simp only [sig, opFaultMask]
          cases p.zBit
          · simp [evalSens_zero, coarsePartR_zero]
          · simp only [↓reduceIte, evalSens_single S _ hj]
            exact sigInCatalogueR_sound nTemp keys buckets kt _ hok
  | prepZ j noisy =>
    simp only [Op.wfR] at hwf
    cases noisy
    · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
    · cases f with
      | none | pair _ _ => simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
      | single p =>
        cases sec
        · have hj : zAncWire j < 144 := by simp [zAncWire]; omega
          simp only [checkOpSiteR] at hok
          simp only [sig, opFaultMask]
          cases p.xBit
          · simp [evalSens_zero, coarsePartR_zero]
          · simp only [↓reduceIte, evalSens_single S _ hj]
            exact sigInCatalogueR_sound nTemp keys buckets kt _ hok
        · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
  | measZ j bit noisy =>
    simp only [Op.wfR] at hwf
    cases noisy
    · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
    · cases f with
      | none | pair _ _ => simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]
      | single p =>
        cases sec
        · have hj : zAncWire j < 144 := by simp [zAncWire]; omega
          simp only [checkOpSiteR] at hok
          simp only [sig, opFaultMask]
          cases p.xBit
          · simp [evalSens_zero, coarsePartR_zero]
          · simp only [↓reduceIte, evalSens_single S _ hj]
            exact sigInCatalogueR_sound nTemp keys buckets kt _ hok
        · simp [sig, opFaultMask, evalSens_zero, coarsePartR_zero]

private theorem opFaultMask_inactive (sec : Sector) (op : Op) (f : PhysFault)
    (hin : f.isActive = false) : opFaultMask sec op f = 0 := by
  cases f with
  | none => cases op <;> simp [opFaultMask]
  | single p =>
    simp only [PhysFault.isActive, bne_eq_false_iff_eq] at hin
    subst hin
    cases op with
    | cnot _ _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n | idle _ n =>
      cases n <;> cases sec <;> simp [opFaultMask, Pauli.sectorBit, Pauli.xBit, Pauli.zBit]
  | pair p1 p2 =>
    simp only [PhysFault.isActive, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hin
    rcases hin with ⟨rfl, rfl⟩
    cases op with
    | cnot _ _ n | prepX _ n | prepZ _ n | measX _ _ n | measZ _ _ n | idle _ n =>
      cases n <;> cases sec <;> simp [opFaultMask, Pauli.sectorBit, Pauli.xBit, Pauli.zBit]

/-- **Parameterized Backward Catalogue Extraction Theorem:** -/
theorem bwdCheckCatalogueR_extract (nTemp : Nat) (sec : Sector) (ops : List Op)
    (hwf : ∀ op ∈ ops, op.wfR (nTemp + 36))
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (hok : bwdCheckCatalogueR nTemp sec ops keys buckets kt = true)
    (hist : List PhysFault) :
    ∃ sigs : List Nat,
      sigs.length ≤ physWeight hist ∧
      xorList sigs = (bwdEvalHistory sec ops (List.zipWith (opFaultMask sec) ops hist) (initSensR (nTemp + 36) sec)).2 ∧
      ∀ s ∈ sigs, coarsePartR nTemp s = 0 ∨ ∃ i < 180, coarsePartR nTemp s = keys.get i ∧ tempPartR nTemp s ∈ buckets.get i := by
  have hok := bwdCheckCatalogueR_sound_aux nTemp sec ops keys buckets kt hok
  suffices ∀ (ops : List Op) (hwf : ∀ op ∈ ops, op.wfR (nTemp + 36)) (S : Vec144 Nat) (hist : List PhysFault),
      (bwdCheckAuxR nTemp sec keys buckets kt ops S).2 = true →
      ∃ sigs : List Nat,
        sigs.length ≤ physWeight hist ∧
        xorList sigs = (bwdEvalHistory sec ops (List.zipWith (opFaultMask sec) ops hist) S).2 ∧
        ∀ s ∈ sigs, coarsePartR nTemp s = 0 ∨ ∃ i < 180, coarsePartR nTemp s = keys.get i ∧ tempPartR nTemp s ∈ buckets.get i by
    exact this ops hwf (initSensR (nTemp + 36) sec) hist hok
  intro ops
  induction ops with
  | nil =>
    intro _ S hist _
    exact ⟨[], Nat.zero_le _, rfl, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons op ops ih =>
    intro hwf S hist hcheck
    have hop : op.wfR (nTemp + 36) := hwf op (List.mem_cons_self ..)
    have hops : ∀ o ∈ ops, o.wfR (nTemp + 36) := fun o ho => hwf o (List.mem_cons_of_mem op ho)
    simp only [bwdCheckAuxR, Bool.and_eq_true] at hcheck
    rw [bwdCheckAuxR_fst] at hcheck
    rcases hcheck with ⟨hhere, hrest⟩
    cases hist with
    | nil =>
      have ⟨sigs, hlen, hxor, hmem⟩ := ih hops S [] hrest
      refine ⟨sigs, hlen, ?_, hmem⟩
      simp only [List.zipWith_nil_right, bwdEvalHistory, List.headD_nil, List.tail_nil]
      have h0 : (if opFaultBefore op then evalSens (stepBwd sec op (bwdEvalHistory sec ops [] S).1) 0
                 else evalSens (bwdEvalHistory sec ops [] S).1 0) = 0 := by
        cases opFaultBefore op <;> simp [evalSens_zero]
      rw [h0, Nat.zero_xor]
      exact hxor.trans (by simp [List.zipWith_nil_right])
    | cons f fs =>
      have ⟨sigs, hlen, hxor, hmem⟩ := ih hops S fs hrest
      simp only [List.zipWith_cons_cons, bwdEvalHistory, List.headD_cons, List.tail_cons]
      rw [bwdEvalHistory_fst]
      cases hact : f.isActive
      · have hm0 : opFaultMask sec op f = 0 := opFaultMask_inactive sec op f hact
        refine ⟨sigs, ?_, ?_, hmem⟩
        · simp [physWeight, hact]; exact hlen
        · have h0 : (if opFaultBefore op then evalSens (stepBwd sec op (bwdSens sec ops S)) 0
                     else evalSens (bwdSens sec ops S) 0) = 0 := by
            cases opFaultBefore op <;> simp [evalSens_zero]
          rw [hm0, h0, Nat.zero_xor]
          exact hxor
      · let S_site := if opFaultBefore op then stepBwd sec op (bwdSens sec ops S) else bwdSens sec ops S
        let s0 := evalSens S_site (opFaultMask sec op f)
        refine ⟨s0 :: sigs, ?_, ?_, ?_⟩
        · simp only [List.length_cons, physWeight, List.filter_cons, hact, ↓reduceIte]
          exact Nat.succ_le_succ hlen
        · rw [xorList_cons, hxor]
          apply congrArg (· ^^^ _)
          dsimp only [s0, S_site]
          cases opFaultBefore op <;> rfl
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact checkOpSiteR_sound nTemp (nTemp + 36) sec keys buckets kt op hop S_site f hhere
          · exact hmem s hs'

theorem bwdCheckCatalogue_extract (sec : Sector) (ops : List Op) (hwf : ∀ op ∈ ops, op.wf)
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (hok : bwdCheckCatalogue sec ops keys buckets kt = true)
    (hist : List PhysFault) :
    ∃ sigs : List Nat,
      sigs.length ≤ physWeight hist ∧
      xorList sigs = (bwdEvalHistory sec ops (List.zipWith (opFaultMask sec) ops hist) (initSens sec)).2 ∧
      ∀ s ∈ sigs, coarsePart s = 0 ∨ ∃ i < 180, coarsePart s = keys.get i ∧ tempPart s ∈ buckets.get i :=
  bwdCheckCatalogueR_extract 252 sec ops hwf keys buckets kt hok hist

/-! ### Weight <= 4 Coarse Exclusion via `PairTrie` -/

/-- Helper universal quantifier over `0..n-1`. -/
def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => p k && go k
  go n

theorem allRange_sound (n : Nat) (p : Nat → Bool) (h : allRange n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    simp only [allRange, allRange.go, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- Universal quantifier over `lo..hi-1`. -/
def allBetween (lo hi : Nat) (p : Nat → Bool) : Bool :=
  allRange (hi - lo) (fun d => p (lo + d))

theorem allBetween_sound (lo hi : Nat) (p : Nat → Bool) (h : allBetween lo hi p = true) :
    ∀ k, lo ≤ k → k < hi → p k = true := by
  intro k hlo hhi
  have h1 := allRange_sound (hi - lo) (fun d => p (lo + d)) h (k - lo) (by omega)
  rwa [show lo + (k - lo) = k by omega] at h1

/-- Check that `pt : PairTrie` faithfully records `(obs, pairs)` for:
    - the empty sum `0` (`obs = 0`),
    - every singleton `i < 180` (`obs = obsPart (keys.get i)`),
    - every ordered pair `i < j < 180` (`obs = obs_i ^^^ obs_j` AND `(i, j) ∈ pairs`). -/
def checkPairTrie (keys : Vec180 Nat) (pt : PairTrie) : Bool :=
  let ok0 := match pt.lookup 0 with
    | some (q, _) => q == 0
    | none => false
  let ok1 := allRange 180 fun i =>
    let k := keys.get i
    match pt.lookup (synPart k) with
    | some (q, _) => q == obsPart k
    | none => false
  let ok2 := allRange 180 fun i =>
    let ki := keys.get i
    let si := synPart ki
    let oi := obsPart ki
    allBetween (i + 1) 180 fun j =>
      let kj := keys.get j
      match pt.lookup (si ^^^ synPart kj) with
      | some (q, ps) => (q == (oi ^^^ obsPart kj)) && ps.contains (i, j)
      | none => false
  ok0 && ok1 && ok2

theorem checkPairTrie_zero (keys : Vec180 Nat) (pt : PairTrie) (h : checkPairTrie keys pt = true) :
    ∃ ps, pt.lookup 0 = some (0, ps) := by
  simp only [checkPairTrie, Bool.and_eq_true] at h
  cases hlu : pt.lookup 0 with
  | none => simp [hlu] at h
  | some p =>
    rcases p with ⟨q, ps⟩
    simp only [hlu, beq_iff_eq] at h
    exact ⟨ps, by rw [h.1.1]⟩

theorem checkPairTrie_one (keys : Vec180 Nat) (pt : PairTrie) (h : checkPairTrie keys pt = true)
    (i : Nat) (hi : i < 180) :
    ∃ ps, pt.lookup (synPart (keys.get i)) = some (obsPart (keys.get i), ps) := by
  simp only [checkPairTrie, Bool.and_eq_true] at h
  have h1 := allRange_sound 180 _ h.1.2 i hi
  cases hlu : pt.lookup (synPart (keys.get i)) with
  | none => simp [hlu] at h1
  | some p =>
    rcases p with ⟨q, ps⟩
    simp only [hlu, beq_iff_eq] at h1
    exact ⟨ps, by rw [h1]⟩

theorem checkPairTrie_two (keys : Vec180 Nat) (pt : PairTrie) (h : checkPairTrie keys pt = true)
    (i j : Nat) (hij : i < j) (hj : j < 180) :
    ∃ ps, pt.lookup (synPart (keys.get i) ^^^ synPart (keys.get j)) =
          some (obsPart (keys.get i) ^^^ obsPart (keys.get j), ps) ∧ (i, j) ∈ ps := by
  simp only [checkPairTrie, Bool.and_eq_true] at h
  have hi : i < 180 := Nat.lt_trans hij hj
  have h1 := allRange_sound 180 _ h.2 i hi
  have h2 := allBetween_sound (i + 1) 180 _ h1 j hij hj
  cases hlu : pt.lookup (synPart (keys.get i) ^^^ synPart (keys.get j)) with
  | none => simp [hlu] at h2
  | some p =>
    rcases p with ⟨q, ps⟩
    simp only [hlu, Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨ps, by rw [h2.1], List.elem_iff.mp h2.2⟩

/-- Any list `xs` of length ≤ 2 with entries `< 180` maps in `pt` to its exact `obsPart`. -/
theorem checkPairTrie_le2 (keys : Vec180 Nat) (pt : PairTrie) (h : checkPairTrie keys pt = true)
    (xs : List Nat) (hlen : xs.length ≤ 2) (hbound : ∀ x ∈ xs, x < 180) :
    ∃ ps, pt.lookup (synPart (xorList (xs.map keys.get))) =
          some (obsPart (xorList (xs.map keys.get)), ps) := by
  match xs with
  | [] =>
    simpa [xorList, synPart_zero, obsPart_zero] using checkPairTrie_zero keys pt h
  | [i] =>
    have hi : i < 180 := hbound i (List.mem_cons_self ..)
    simpa [xorList_cons, xorList_nil, Nat.xor_zero] using checkPairTrie_one keys pt h i hi
  | [i, j] =>
    have hi : i < 180 := hbound i (List.mem_cons_self ..)
    have hj : j < 180 := hbound j (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [List.map_cons, List.map_nil, xorList_cons, xorList_nil, Nat.xor_zero,
      synPart_xor, obsPart_xor]
    by_cases hlt : i < j
    · obtain ⟨ps, hlu, _⟩ := checkPairTrie_two keys pt h i j hlt hj
      exact ⟨ps, hlu⟩
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.xor_self]
        exact checkPairTrie_zero keys pt h
      · have hgt : j < i := by omega
        obtain ⟨ps, hlu, _⟩ := checkPairTrie_two keys pt h j i hgt hi
        rw [Nat.xor_comm (synPart (keys.get i)), Nat.xor_comm (obsPart (keys.get i))]
        exact ⟨ps, hlu⟩
  | _ :: _ :: _ :: _ => simp at hlen

/-- **Weight ≤ 4 Coarse Exclusion Theorem:**
    If `checkPairTrie keys pt = true`, then NO list of ≤ 4 coarse indices `< 180`
    can have zero syndrome XOR and nonzero observable XOR! -/
theorem checkPairTrie_no_bad_le4 (keys : Vec180 Nat) (pt : PairTrie) (h : checkPairTrie keys pt = true)
    (xs : List Nat) (hlen : xs.length ≤ 4) (hbound : ∀ x ∈ xs, x < 180)
    (hsyn : synPart (xorList (xs.map keys.get)) = 0) :
    obsPart (xorList (xs.map keys.get)) = 0 := by
  let a := xs.take 2
  let b := xs.drop 2
  have hab : a ++ b = xs := List.take_append_drop 2 xs
  have ha_len : a.length ≤ 2 := by simp [a]; omega
  have hb_len : b.length ≤ 2 := by simp [b]; omega
  have ha_bnd : ∀ x ∈ a, x < 180 := fun x hx => hbound x (List.mem_of_mem_take hx)
  have hb_bnd : ∀ x ∈ b, x < 180 := fun x hx => hbound x (List.mem_of_mem_drop hx)
  obtain ⟨psa, hlua⟩ := checkPairTrie_le2 keys pt h a ha_len ha_bnd
  obtain ⟨psb, hlub⟩ := checkPairTrie_le2 keys pt h b hb_len hb_bnd
  have hsyn_eq : synPart (xorList (a.map keys.get)) = synPart (xorList (b.map keys.get)) := by
    rw [← hab, List.map_append, xorList_append, synPart_xor] at hsyn
    exact nat_xor_eq_zero_iff hsyn
  rw [hsyn_eq] at hlua
  rw [hlua] at hlub
  injection hlub with hpair
  have hobs_eq : obsPart (xorList (a.map keys.get)) = obsPart (xorList (b.map keys.get)) :=
    congrArg Prod.fst hpair
  rw [← hab, List.map_append, xorList_append, obsPart_xor, hobs_eq, Nat.xor_self]

/-! ### Torus Symmetry Reduction on the 180-Bucket Quotient -/

/-- A single symmetry generator on the 180 coarse keys/buckets (e.g., `dx=1` or `dy=1`),
    with linear actions on 36-bit syndrome, 12-bit observable (via `tObsM obs ^^^ tObsN syn`
    with `tObsM` invertible), and 252-bit temporal record. -/
structure BucketSym (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) where
  perm : Nat → Nat
  tSyn : Nat → Nat
  tObsM : Nat → Nat
  tObsN : Nat → Nat
  tTemp : Nat → Nat
  perm_lt : ∀ i < 180, perm i < 180
  perm_inj : ∀ i < 180, ∀ j < 180, perm i = perm j → i = j
  tSyn_zero : tSyn 0 = 0
  tSyn_xor : ∀ a b, tSyn (a ^^^ b) = tSyn a ^^^ tSyn b
  tObsM_zero_iff : ∀ o < 4096, tObsM o = 0 ↔ o = 0
  tObsM_xor : ∀ a b, tObsM (a ^^^ b) = tObsM a ^^^ tObsM b
  tObsN_zero : tObsN 0 = 0
  tObsN_xor : ∀ a b, tObsN (a ^^^ b) = tObsN a ^^^ tObsN b
  tTemp_zero : tTemp 0 = 0
  tTemp_xor : ∀ a b, tTemp (a ^^^ b) = tTemp a ^^^ tTemp b
  syn_compat : ∀ i < 180, synPart (keys.get (perm i)) = tSyn (synPart (keys.get i))
  obs_compat : ∀ i < 180, obsPart (keys.get (perm i)) = tObsM (obsPart (keys.get i)) ^^^ tObsN (synPart (keys.get i))
  obs_lt : ∀ i < 180, obsPart (keys.get i) < 4096
  bucket_compat : ∀ i < 180, ∀ t ∈ buckets.get i, tTemp t ∈ buckets.get (perm i)

/-- A silent logical 5-tuple on the 180-bucket quotient. -/
def Bad5Witness (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (i1 i2 i3 i4 i5 : Nat) : Prop :=
  i1 < 180 ∧ i2 < 180 ∧ i3 < 180 ∧ i4 < 180 ∧ i5 < 180 ∧
  i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i1 ≠ i5 ∧
  i2 ≠ i3 ∧ i2 ≠ i4 ∧ i2 ≠ i5 ∧
  i3 ≠ i4 ∧ i3 ≠ i5 ∧ i4 ≠ i5 ∧
  synPart (keys.get i1) ^^^ synPart (keys.get i2) ^^^ synPart (keys.get i3) ^^^
    synPart (keys.get i4) ^^^ synPart (keys.get i5) = 0 ∧
  obsPart (keys.get i1) ^^^ obsPart (keys.get i2) ^^^ obsPart (keys.get i3) ^^^
    obsPart (keys.get i4) ^^^ obsPart (keys.get i5) ≠ 0 ∧
  ∃ t1 ∈ buckets.get i1, ∃ t2 ∈ buckets.get i2, ∃ t3 ∈ buckets.get i3,
    ∃ t4 ∈ buckets.get i4, ∃ t5 ∈ buckets.get i5,
    t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 = 0

private theorem xor_lt_4096 {a b : Nat} (ha : a < 4096) (hb : b < 4096) : a ^^^ b < 4096 := by
  exact Nat.xor_lt_two_pow (n := 12) ha hb

private theorem xor_pair_rearr (a1 b1 a2 b2 : Nat) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) = (a1 ^^^ a2) ^^^ (b1 ^^^ b2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a1.testBit i <;> cases b1.testBit i <;> cases a2.testBit i <;> cases b2.testBit i <;> rfl

private theorem xor_pair5_rearr (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Nat) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^ (a4 ^^^ b4) ^^^ (a5 ^^^ b5) =
    (a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5) ^^^ (b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5) := by
  rw [xor_pair_rearr a1 b1 a2 b2, xor_pair_rearr _ _ a3 b3,
      xor_pair_rearr _ _ a4 b4, xor_pair_rearr _ _ a5 b5]

/-- Applying a `BucketSym` preserves `Bad5Witness`. -/
theorem BucketSym.map_bad5 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    (sym : BucketSym keys buckets) {i1 i2 i3 i4 i5 : Nat}
    (h : Bad5Witness keys buckets i1 i2 i3 i4 i5) :
    Bad5Witness keys buckets (sym.perm i1) (sym.perm i2) (sym.perm i3) (sym.perm i4) (sym.perm i5) := by
  rcases h with ⟨h1, h2, h3, h4, h5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
    hsyn, hobs, t1, ht1, t2, ht2, t3, ht3, t4, ht4, t5, ht5, htzero⟩
  refine ⟨sym.perm_lt _ h1, sym.perm_lt _ h2, sym.perm_lt _ h3, sym.perm_lt _ h4, sym.perm_lt _ h5,
    fun e => n12 (sym.perm_inj _ h1 _ h2 e), fun e => n13 (sym.perm_inj _ h1 _ h3 e),
    fun e => n14 (sym.perm_inj _ h1 _ h4 e), fun e => n15 (sym.perm_inj _ h1 _ h5 e),
    fun e => n23 (sym.perm_inj _ h2 _ h3 e), fun e => n24 (sym.perm_inj _ h2 _ h4 e),
    fun e => n25 (sym.perm_inj _ h2 _ h5 e), fun e => n34 (sym.perm_inj _ h3 _ h4 e),
    fun e => n35 (sym.perm_inj _ h3 _ h5 e), fun e => n45 (sym.perm_inj _ h4 _ h5 e),
    ?_, ?_,
    sym.tTemp t1, sym.bucket_compat _ h1 _ ht1,
    sym.tTemp t2, sym.bucket_compat _ h2 _ ht2,
    sym.tTemp t3, sym.bucket_compat _ h3 _ ht3,
    sym.tTemp t4, sym.bucket_compat _ h4 _ ht4,
    sym.tTemp t5, sym.bucket_compat _ h5 _ ht5, ?_⟩
  · rw [sym.syn_compat _ h1, sym.syn_compat _ h2, sym.syn_compat _ h3,
        sym.syn_compat _ h4, sym.syn_compat _ h5]
    rw [← sym.tSyn_xor, ← sym.tSyn_xor, ← sym.tSyn_xor, ← sym.tSyn_xor, hsyn, sym.tSyn_zero]
  · rw [sym.obs_compat _ h1, sym.obs_compat _ h2, sym.obs_compat _ h3,
        sym.obs_compat _ h4, sym.obs_compat _ h5]
    have hrearr :
        (sym.tObsM (obsPart (keys.get i1)) ^^^ sym.tObsN (synPart (keys.get i1))) ^^^
        (sym.tObsM (obsPart (keys.get i2)) ^^^ sym.tObsN (synPart (keys.get i2))) ^^^
        (sym.tObsM (obsPart (keys.get i3)) ^^^ sym.tObsN (synPart (keys.get i3))) ^^^
        (sym.tObsM (obsPart (keys.get i4)) ^^^ sym.tObsN (synPart (keys.get i4))) ^^^
        (sym.tObsM (obsPart (keys.get i5)) ^^^ sym.tObsN (synPart (keys.get i5))) =
        sym.tObsM (obsPart (keys.get i1) ^^^ obsPart (keys.get i2) ^^^ obsPart (keys.get i3) ^^^
                   obsPart (keys.get i4) ^^^ obsPart (keys.get i5)) ^^^
        sym.tObsN (synPart (keys.get i1) ^^^ synPart (keys.get i2) ^^^ synPart (keys.get i3) ^^^
                   synPart (keys.get i4) ^^^ synPart (keys.get i5)) := by
      rw [sym.tObsM_xor, sym.tObsM_xor, sym.tObsM_xor, sym.tObsM_xor]
      rw [sym.tObsN_xor, sym.tObsN_xor, sym.tObsN_xor, sym.tObsN_xor]
      exact xor_pair5_rearr _ _ _ _ _ _ _ _ _ _
    rw [hrearr, hsyn, sym.tObsN_zero, Nat.xor_zero]
    have hlt : obsPart (keys.get i1) ^^^ obsPart (keys.get i2) ^^^ obsPart (keys.get i3) ^^^
               obsPart (keys.get i4) ^^^ obsPart (keys.get i5) < 4096 :=
      xor_lt_4096 (xor_lt_4096 (xor_lt_4096 (xor_lt_4096 (sym.obs_lt _ h1) (sym.obs_lt _ h2))
        (sym.obs_lt _ h3)) (sym.obs_lt _ h4)) (sym.obs_lt _ h5)
    intro h0
    exact hobs ((sym.tObsM_zero_iff _ hlt).mp h0)
  · rw [← sym.tTemp_xor, ← sym.tTemp_xor, ← sym.tTemp_xor, ← sym.tTemp_xor, htzero, sym.tTemp_zero]

/-- Pure `n`-fold function iteration (avoids Mathlib dependency). -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

/-- Iterated application of a `BucketSym`. -/
theorem BucketSym.iter_bad5 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    (sym : BucketSym keys buckets) (n : Nat) {i1 i2 i3 i4 i5 : Nat}
    (h : Bad5Witness keys buckets i1 i2 i3 i4 i5) :
    Bad5Witness keys buckets (iterN sym.perm n i1) (iterN sym.perm n i2) (iterN sym.perm n i3)
      (iterN sym.perm n i4) (iterN sym.perm n i5) := by
  induction n generalizing i1 i2 i3 i4 i5 with
  | zero => exact h
  | succ n ih => exact ih (sym.map_bad5 h)

/-- Adjacent swap helpers for `Bad5Witness`. -/
private theorem Bad5Witness.swap12 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {x1 x2 x3 x4 x5 : Nat} (hw : Bad5Witness keys buckets x1 x2 x3 x4 x5) :
    Bad5Witness keys buckets x2 x1 x3 x4 x5 := by
  rcases hw with ⟨h1, h2, h3, h4, h5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
    hsyn, hobs, t1, ht1, t2, ht2, t3, ht3, t4, ht4, t5, ht5, ht0⟩
  refine ⟨h2, h1, h3, h4, h5, n12.symm, n23, n24, n25, n13, n14, n15, n34, n35, n45, ?_, ?_,
    t2, ht2, t1, ht1, t3, ht3, t4, ht4, t5, ht5, ?_⟩
  · rwa [Nat.xor_comm (synPart (keys.get x2))]
  · rwa [Nat.xor_comm (obsPart (keys.get x2))]
  · rwa [Nat.xor_comm t2]

private theorem Bad5Witness.swap23 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {x1 x2 x3 x4 x5 : Nat} (hw : Bad5Witness keys buckets x1 x2 x3 x4 x5) :
    Bad5Witness keys buckets x1 x3 x2 x4 x5 := by
  rcases hw with ⟨h1, h2, h3, h4, h5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
    hsyn, hobs, t1, ht1, t2, ht2, t3, ht3, t4, ht4, t5, ht5, ht0⟩
  refine ⟨h1, h3, h2, h4, h5, n13, n12, n14, n15, n23.symm, n34, n35, n24, n25, n45, ?_, ?_,
    t1, ht1, t3, ht3, t2, ht2, t4, ht4, t5, ht5, ?_⟩
  · rw [Nat.xor_assoc (synPart (keys.get x1)), Nat.xor_comm (synPart (keys.get x3)), ← Nat.xor_assoc]; exact hsyn
  · rw [Nat.xor_assoc (obsPart (keys.get x1)), Nat.xor_comm (obsPart (keys.get x3)), ← Nat.xor_assoc]; exact hobs
  · rw [Nat.xor_assoc t1, Nat.xor_comm t3, ← Nat.xor_assoc]; exact ht0

private theorem Bad5Witness.swap34 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {x1 x2 x3 x4 x5 : Nat} (hw : Bad5Witness keys buckets x1 x2 x3 x4 x5) :
    Bad5Witness keys buckets x1 x2 x4 x3 x5 := by
  rcases hw with ⟨h1, h2, h3, h4, h5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
    hsyn, hobs, t1, ht1, t2, ht2, t3, ht3, t4, ht4, t5, ht5, ht0⟩
  refine ⟨h1, h2, h4, h3, h5, n12, n14, n13, n15, n24, n23, n25, n34.symm, n45, n35, ?_, ?_,
    t1, ht1, t2, ht2, t4, ht4, t3, ht3, t5, ht5, ?_⟩
  · rw [Nat.xor_assoc (synPart (keys.get x1) ^^^ synPart (keys.get x2)),
        Nat.xor_comm (synPart (keys.get x4)), ← Nat.xor_assoc]; exact hsyn
  · rw [Nat.xor_assoc (obsPart (keys.get x1) ^^^ obsPart (keys.get x2)),
        Nat.xor_comm (obsPart (keys.get x4)), ← Nat.xor_assoc]; exact hobs
  · rw [Nat.xor_assoc (t1 ^^^ t2), Nat.xor_comm t4, ← Nat.xor_assoc]; exact ht0

private theorem Bad5Witness.swap45 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {x1 x2 x3 x4 x5 : Nat} (hw : Bad5Witness keys buckets x1 x2 x3 x4 x5) :
    Bad5Witness keys buckets x1 x2 x3 x5 x4 := by
  rcases hw with ⟨h1, h2, h3, h4, h5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
    hsyn, hobs, t1, ht1, t2, ht2, t3, ht3, t4, ht4, t5, ht5, ht0⟩
  refine ⟨h1, h2, h3, h5, h4, n12, n13, n15, n14, n23, n25, n24, n35, n34, n45.symm, ?_, ?_,
    t1, ht1, t2, ht2, t3, ht3, t5, ht5, t4, ht4, ?_⟩
  · rw [Nat.xor_assoc (synPart (keys.get x1) ^^^ synPart (keys.get x2) ^^^ synPart (keys.get x3)),
        Nat.xor_comm (synPart (keys.get x5)), ← Nat.xor_assoc]; exact hsyn
  · rw [Nat.xor_assoc (obsPart (keys.get x1) ^^^ obsPart (keys.get x2) ^^^ obsPart (keys.get x3)),
        Nat.xor_comm (obsPart (keys.get x5)), ← Nat.xor_assoc]; exact hobs
  · rw [Nat.xor_assoc (t1 ^^^ t2 ^^^ t3), Nat.xor_comm t5, ← Nat.xor_assoc]; exact ht0

/-- Sort positions 2..5 of a `Bad5Witness` without touching position 1. -/
theorem Bad5Witness.sort_tail4 {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {r x2 x3 x4 x5 : Nat}
    (hr2 : r < x2) (hr3 : r < x3) (hr4 : r < x4) (hr5 : r < x5)
    (h : Bad5Witness keys buckets r x2 x3 x4 x5) :
    ∃ b c d e, r < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 180 ∧
      Bad5Witness keys buckets r b c d e := by
  have min2 : ∀ {lo a b c d : Nat}, lo < c → lo < d → Bad5Witness keys buckets r a b c d →
      ∃ c' d', lo < c' ∧ lo < d' ∧ c' < d' ∧ Bad5Witness keys buckets r a b c' d' := by
    intro lo a b c d hrc hrd hw
    by_cases hlt : c < d
    · exact ⟨c, d, hrc, hrd, hlt, hw⟩
    · have hne := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨d, c, hrd, hrc, by omega, Bad5Witness.swap45 hw⟩
  have min3 : ∀ {lo a b c d : Nat}, lo < b → lo < c → lo < d → Bad5Witness keys buckets r a b c d →
      ∃ b' c' d', lo < b' ∧ lo < c' ∧ lo < d' ∧ b' < c' ∧ b' < d' ∧
        Bad5Witness keys buckets r a b' c' d' := by
    intro lo a b c d hrb hrc hrd hw
    obtain ⟨c1, d1, hrc1, hrd1, hcd1, w1⟩ := min2 hrc hrd hw
    by_cases hlt : b < c1
    · exact ⟨b, c1, d1, hrb, hrc1, hrd1, hlt, by omega, w1⟩
    · have hne := w1.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨c1, b, d1, hrc1, hrb, hrd1, by omega, hcd1, Bad5Witness.swap34 w1⟩
  have min4 : ∀ {lo a b c d : Nat}, lo < a → lo < b → lo < c → lo < d → Bad5Witness keys buckets r a b c d →
      ∃ a' b' c' d', lo < a' ∧ lo < b' ∧ lo < c' ∧ lo < d' ∧ a' < b' ∧ a' < c' ∧ a' < d' ∧
        Bad5Witness keys buckets r a' b' c' d' := by
    intro lo a b c d hra hrb hrc hrd hw
    obtain ⟨b1, c1, d1, hrb1, hrc1, hrd1, hbc1, hbd1, w1⟩ := min3 hrb hrc hrd hw
    by_cases hlt : a < b1
    · exact ⟨a, b1, c1, d1, hra, hrb1, hrc1, hrd1, hlt, by omega, by omega, w1⟩
    · have hne := w1.2.2.2.2.2.2.2.2.2.1
      exact ⟨b1, a, c1, d1, hrb1, hra, hrc1, hrd1, by omega, hbc1, hbd1, Bad5Witness.swap23 w1⟩
  obtain ⟨b, y3, y4, y5, hrb, _, _, _, hby3, hby4, hby5, w1⟩ := min4 hr2 hr3 hr4 hr5 h
  obtain ⟨c', u4, u5, hbc', _, _, hcu4, hcu5, w2'⟩ := min3 hby3 hby4 hby5 w1
  obtain ⟨d', e', hcd', _, hde', w3'⟩ := min2 hcu4 hcu5 w2'
  exact ⟨b, c', d', e', hrb, hbc', hcd', hde', w3'.2.2.2.2.1, w3'⟩

/-- Move the minimum of 5 elements of a `Bad5Witness` to position 1. -/
theorem Bad5Witness.move_min_first {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {x1 x2 x3 x4 x5 : Nat} (h : Bad5Witness keys buckets x1 x2 x3 x4 x5) :
    ∃ a b c d e, a < b ∧ a < c ∧ a < d ∧ a < e ∧ Bad5Witness keys buckets a b c d e := by
  have m45 : ∀ {p1 p2 p3 p4 p5 : Nat}, Bad5Witness keys buckets p1 p2 p3 p4 p5 →
      ∃ q4 q5, q4 < q5 ∧ Bad5Witness keys buckets p1 p2 p3 q4 q5 := by
    intro p1 p2 p3 p4 p5 hw
    by_cases hlt : p4 < p5
    · exact ⟨p4, p5, hlt, hw⟩
    · have hne := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨p5, p4, by omega, Bad5Witness.swap45 hw⟩
  have m34 : ∀ {p1 p2 p3 p4 p5 : Nat}, Bad5Witness keys buckets p1 p2 p3 p4 p5 →
      ∃ q3 q4 q5, q3 < q4 ∧ q3 < q5 ∧ Bad5Witness keys buckets p1 p2 q3 q4 q5 := by
    intro p1 p2 p3 p4 p5 hw
    obtain ⟨q4, q5, h45, w1⟩ := m45 hw
    by_cases hlt : p3 < q4
    · exact ⟨p3, q4, q5, hlt, by omega, w1⟩
    · have hne := w1.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨q4, p3, q5, by omega, h45, Bad5Witness.swap34 w1⟩
  have m23 : ∀ {p1 p2 p3 p4 p5 : Nat}, Bad5Witness keys buckets p1 p2 p3 p4 p5 →
      ∃ q2 q3 q4 q5, q2 < q3 ∧ q2 < q4 ∧ q2 < q5 ∧ Bad5Witness keys buckets p1 q2 q3 q4 q5 := by
    intro p1 p2 p3 p4 p5 hw
    obtain ⟨q3, q4, q5, h34, h35, w1⟩ := m34 hw
    by_cases hlt : p2 < q3
    · exact ⟨p2, q3, q4, q5, hlt, by omega, by omega, w1⟩
    · have hne := w1.2.2.2.2.2.2.2.2.2.1
      exact ⟨q3, p2, q4, q5, by omega, h34, h35, Bad5Witness.swap23 w1⟩
  obtain ⟨q2, q3, q4, q5, h23, h24, h25, w1⟩ := m23 h
  by_cases hlt : x1 < q2
  · exact ⟨x1, q2, q3, q4, q5, hlt, by omega, by omega, by omega, w1⟩
  · have hne := w1.2.2.2.2.2.1
    exact ⟨q2, x1, q3, q4, q5, by omega, h23, h24, h25, Bad5Witness.swap12 w1⟩

/-- Standard torus generator permutation on `0..179` (`5` orbits of size `36`):
    shifts `x` by `+1 mod 6` within each orbit. -/
def permTorusX (i : Nat) : Nat :=
  36 * (i / 36) + 6 * (((i % 36) / 6 + 1) % 6) + ((i % 36) % 6)

/-- Standard torus generator permutation on `0..179`:
    shifts `y` by `+1 mod 6` within each orbit. -/
def permTorusY (i : Nat) : Nat :=
  36 * (i / 36) + 6 * ((i % 36) / 6) + (((i % 36) % 6 + 1) % 6)

private theorem permTorusX_orbit (i : Nat) : permTorusX i / 36 = i / 36 := by
  unfold permTorusX; omega

private theorem permTorusY_orbit (i : Nat) : permTorusY i / 36 = i / 36 := by
  unfold permTorusY; omega

private theorem permTorusX_iter_orbit (n i : Nat) : iterN permTorusX n i / 36 = i / 36 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [iterN]; rw [ih, permTorusX_orbit]

private theorem permTorusY_iter_orbit (n i : Nat) : iterN permTorusY n i / 36 = i / 36 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [iterN]; rw [ih, permTorusY_orbit]

private theorem permTorusX_iter (n i : Nat) :
    iterN permTorusX n i = 36 * (i / 36) + 6 * (((i % 36) / 6 + n) % 6) + ((i % 36) % 6) := by
  induction n generalizing i with
  | zero => simp [iterN]; omega
  | succ n ih => simp only [iterN, ih, permTorusX]; omega

private theorem permTorusY_iter (n i : Nat) :
    iterN permTorusY n i = 36 * (i / 36) + 6 * ((i % 36) / 6) + (((i % 36) % 6 + n) % 6) := by
  induction n generalizing i with
  | zero => simp [iterN]; omega
  | succ n ih => simp only [iterN, ih, permTorusY]; omega

/-! ### Complete Orbit-Representative Triple + Dual-Parity Checker -/

/-- Separator lookup trie mapping a 5-tuple `(r, b, c, d, e)` (hashed) to its 252-bit dual vector. -/
abbrev SepEntry := (Nat × Nat × Nat × Nat × Nat) × Nat
abbrev SepTrie := Trie12 (List SepEntry)

@[inline] def hashTuple5 (r b c d e : Nat) : Nat :=
  let h := r * 31 + b * 131 + c * 521 + d * 2053 + e * 8209
  ((h * 2654435769) >>> 24) &&& 4095

def SepTrie.lookup (t : SepTrie) (r b c d e : Nat) : Option Nat :=
  let rec go : List SepEntry → Option Nat
    | [] => none
    | ((r', b', c', d', e'), dual) :: rest =>
      if r' == r && b' == b && c' == c && d' == d && e' == e then some dual else go rest
  go (t.get (hashTuple5 r b c d e))

/-- Core triple check parameterized by dual-parity guard (`guards256` or `guards512`). -/
def checkOneTripleCoreG (guard : Nat → List (List Nat) → Bool)
    (buckets : Vec180 (List Nat)) (r b c q : Nat)
    (lu : Option (Nat × List (Nat × Nat))) (stlu : Nat → Nat → Option Nat) : Bool :=
  match lu with
  | none => true
  | some (q_pair, ps) =>
    if q_pair == q then true
    else
      ps.all fun (d, e) =>
        if c < d && d < e then
          match stlu d e with
          | none => false
          | some dual =>
            guard dual [buckets.get r, buckets.get b, buckets.get c, buckets.get d, buckets.get e]
        else true

def checkOneTripleG (guard : Nat → List (List Nat) → Bool)
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (pt : PairTrie) (st : SepTrie) (r b c : Nat) : Bool :=
  let kr := keys.get r
  let kb := keys.get b
  let kc := keys.get c
  checkOneTripleCoreG guard buckets r b c (obsPart kr ^^^ obsPart kb ^^^ obsPart kc)
    (pt.lookup (synPart kr ^^^ synPart kb ^^^ synPart kc)) (st.lookup r b c)

def checkOrbitRepG (guard : Nat → List (List Nat) → Bool)
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (pt : PairTrie) (st : SepTrie) (r : Nat) : Bool :=
  allBetween (r + 1) 180 fun b =>
    allBetween (b + 1) 180 fun c =>
      checkOneTripleG guard keys buckets pt st r b c

abbrev checkOrbitRep := checkOrbitRepG guards256
abbrev checkOrbitRep512 := checkOrbitRepG guards512

private theorem checkOneTripleCoreG_sound (guard : Nat → List (List Nat) → Bool)
    (hguard : ∀ dual g1 g2 g3 g4 g5, guard dual [g1, g2, g3, g4, g5] = true →
      ∀ {t1 t2 t3 t4 t5}, t1 ∈ g1 → t2 ∈ g2 → t3 ∈ g3 → t4 ∈ g4 → t5 ∈ g5 →
        t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0)
    (buckets : Vec180 (List Nat))
    (r b c d e q q_pair : Nat) (ps : List (Nat × Nat))
    (stlu : Nat → Nat → Option Nat)
    (hchk : checkOneTripleCoreG guard buckets r b c q (some (q_pair, ps)) stlu = true)
    (hobs_ne : q_pair ≠ q) (hmem_de : (d, e) ∈ ps) (hcd : c < d) (hde : d < e)
    {t1 t2 t3 t4 t5 : Nat}
    (ht1 : t1 ∈ buckets.get r) (ht2 : t2 ∈ buckets.get b) (ht3 : t3 ∈ buckets.get c)
    (ht4 : t4 ∈ buckets.get d) (ht5 : t5 ∈ buckets.get e)
    (ht0 : t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 = 0) : False := by
  unfold checkOneTripleCoreG at hchk
  have hbeq : (q_pair == q) = false := beq_false_of_ne hobs_ne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
  have hall := List.all_eq_true.mp hchk (d, e) hmem_de
  simp only [hcd, hde, decide_true, Bool.and_true, ↓reduceIte] at hall
  cases hst : stlu d e with
  | none => rw [hst] at hall; cases hall
  | some dual =>
    rw [hst] at hall
    exact hguard dual _ _ _ _ _ hall ht1 ht2 ht3 ht4 ht5 ht0

theorem checkOneTripleG_sound (guard : Nat → List (List Nat) → Bool)
    (hguard : ∀ dual g1 g2 g3 g4 g5, guard dual [g1, g2, g3, g4, g5] = true →
      ∀ {t1 t2 t3 t4 t5}, t1 ∈ g1 → t2 ∈ g2 → t3 ∈ g3 → t4 ∈ g4 → t5 ∈ g5 →
        t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0)
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (pt : PairTrie) (st : SepTrie) (r b c d e : Nat)
    (hpt : checkPairTrie keys pt = true)
    (hchk : checkOneTripleG guard keys buckets pt st r b c = true)
    (hcd : c < d) (hde : d < e) (he : e < 180)
    (hsyn : synPart (keys.get r) ^^^ synPart (keys.get b) ^^^ synPart (keys.get c) ^^^
            synPart (keys.get d) ^^^ synPart (keys.get e) = 0)
    (hobs : obsPart (keys.get r) ^^^ obsPart (keys.get b) ^^^ obsPart (keys.get c) ^^^
            obsPart (keys.get d) ^^^ obsPart (keys.get e) ≠ 0)
    {t1 t2 t3 t4 t5 : Nat}
    (ht1 : t1 ∈ buckets.get r) (ht2 : t2 ∈ buckets.get b) (ht3 : t3 ∈ buckets.get c)
    (ht4 : t4 ∈ buckets.get d) (ht5 : t5 ∈ buckets.get e)
    (ht0 : t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 = 0) : False := by
  obtain ⟨ps, hlu_de, hmem_de⟩ := checkPairTrie_two keys pt hpt d e hde he
  have hsyn_eq : synPart (keys.get r) ^^^ synPart (keys.get b) ^^^ synPart (keys.get c) =
                 synPart (keys.get d) ^^^ synPart (keys.get e) := by
    have hassoc : (synPart (keys.get r) ^^^ synPart (keys.get b) ^^^ synPart (keys.get c)) ^^^
                  (synPart (keys.get d) ^^^ synPart (keys.get e)) = 0 := by
      rw [← Nat.xor_assoc]; exact hsyn
    exact nat_xor_eq_zero_iff hassoc
  have hobs_ne : obsPart (keys.get d) ^^^ obsPart (keys.get e) ≠
                 obsPart (keys.get r) ^^^ obsPart (keys.get b) ^^^ obsPart (keys.get c) := by
    intro heq
    apply hobs
    have hassoc : (obsPart (keys.get r) ^^^ obsPart (keys.get b) ^^^ obsPart (keys.get c)) ^^^
                  (obsPart (keys.get d) ^^^ obsPart (keys.get e)) = 0 := by
      rw [← heq, Nat.xor_self]
    rw [← Nat.xor_assoc] at hassoc
    exact hassoc
  unfold checkOneTripleG at hchk
  dsimp only at hchk
  rw [hsyn_eq, hlu_de] at hchk
  exact checkOneTripleCoreG_sound guard hguard buckets r b c d e _ _ ps (st.lookup r b c)
    hchk hobs_ne hmem_de hcd hde ht1 ht2 ht3 ht4 ht5 ht0

theorem checkOrbitRepG_sound (guard : Nat → List (List Nat) → Bool)
    (hguard : ∀ dual g1 g2 g3 g4 g5, guard dual [g1, g2, g3, g4, g5] = true →
      ∀ {t1 t2 t3 t4 t5}, t1 ∈ g1 → t2 ∈ g2 → t3 ∈ g3 → t4 ∈ g4 → t5 ∈ g5 →
        t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0)
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat))
    (pt : PairTrie) (st : SepTrie) (r : Nat)
    (hpt : checkPairTrie keys pt = true)
    (horb : checkOrbitRepG guard keys buckets pt st r = true)
    {b c d e : Nat} (hrb : r < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 180) :
    ¬ Bad5Witness keys buckets r b c d e := by
  intro hw
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsyn, hobs,
    t1, ht1, t2, ht2, t3, ht3, t4, ht4, t5, ht5, ht0⟩
  have hb180 : b < 180 := by omega
  have hc180 : c < 180 := by omega
  unfold checkOrbitRepG at horb
  have h1 := allBetween_sound (r + 1) 180 _ horb b hrb hb180
  have hchk := allBetween_sound (b + 1) 180 _ h1 c hbc hc180
  exact checkOneTripleG_sound guard hguard keys buckets pt st r b c d e hpt hchk hcd hde he hsyn hobs ht1 ht2 ht3 ht4 ht5 ht0

theorem no_bad5_of_orbit_repsG (guard : Nat → List (List Nat) → Bool)
    (hguard : ∀ dual g1 g2 g3 g4 g5, guard dual [g1, g2, g3, g4, g5] = true →
      ∀ {t1 t2 t3 t4 t5}, t1 ∈ g1 → t2 ∈ g2 → t3 ∈ g3 → t4 ∈ g4 → t5 ∈ g5 →
        t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0)
    {keys : Vec180 Nat} {buckets : Vec180 (List Nat)}
    {pt : PairTrie} {st : SepTrie}
    (hpt : checkPairTrie keys pt = true)
    (symX : BucketSym keys buckets) (hsymX : symX.perm = permTorusX)
    (symY : BucketSym keys buckets) (hsymY : symY.perm = permTorusY)
    (h0 : checkOrbitRepG guard keys buckets pt st 0 = true)
    (h1 : checkOrbitRepG guard keys buckets pt st 36 = true)
    (h2 : checkOrbitRepG guard keys buckets pt st 72 = true)
    (h3 : checkOrbitRepG guard keys buckets pt st 108 = true)
    (h4 : checkOrbitRepG guard keys buckets pt st 144 = true)
    {i1 i2 i3 i4 i5 : Nat} :
    ¬ Bad5Witness keys buckets i1 i2 i3 i4 i5 := by
  intro hw
  obtain ⟨a, b, c, d, e, hab, hac, had, hae, hw1⟩ := Bad5Witness.move_min_first hw
  have ha180 : a < 180 := hw1.1
  let o := a / 36
  let nx := (6 - (a % 36) / 6) % 6
  let ny := (6 - (a % 36) % 6) % 6
  have hw2 := symX.iter_bad5 nx hw1
  have hw3 := symY.iter_bad5 ny hw2
  rw [hsymX] at hw2 hw3
  rw [hsymY] at hw3
  have ha_eq : iterN permTorusY ny (iterN permTorusX nx a) = 36 * o := by
    rw [permTorusX_iter, permTorusY_iter]
    simp only [o, nx, ny]
    omega
  have hge_of_gt : ∀ k, a < k → 36 * o ≤ iterN permTorusY ny (iterN permTorusX nx k) := by
    intro k hak
    have horb : iterN permTorusY ny (iterN permTorusX nx k) / 36 = k / 36 := by
      rw [permTorusY_iter_orbit, permTorusX_iter_orbit]
    have hko : o ≤ k / 36 := Nat.div_le_div_right (Nat.le_of_lt hak)
    omega
  rw [ha_eq] at hw3
  have hb_gt : 36 * o < iterN permTorusY ny (iterN permTorusX nx b) :=
    Nat.lt_of_le_of_ne (hge_of_gt b hab) hw3.2.2.2.2.2.1
  have hc_gt : 36 * o < iterN permTorusY ny (iterN permTorusX nx c) :=
    Nat.lt_of_le_of_ne (hge_of_gt c hac) hw3.2.2.2.2.2.2.1
  have hd_gt : 36 * o < iterN permTorusY ny (iterN permTorusX nx d) :=
    Nat.lt_of_le_of_ne (hge_of_gt d had) hw3.2.2.2.2.2.2.2.1
  have he_gt : 36 * o < iterN permTorusY ny (iterN permTorusX nx e) :=
    Nat.lt_of_le_of_ne (hge_of_gt e hae) hw3.2.2.2.2.2.2.2.2.1
  obtain ⟨b', c', d', e', hrb, hbc, hcd, hde, he180, hw4⟩ :=
    Bad5Witness.sort_tail4 hb_gt hc_gt hd_gt he_gt hw3
  have ho5 : o < 5 := by simp only [o]; omega
  match ho : o with
  | 0 => exact checkOrbitRepG_sound guard hguard keys buckets pt st 0 hpt h0 hrb hbc hcd hde he180 hw4
  | 1 => exact checkOrbitRepG_sound guard hguard keys buckets pt st 36 hpt h1 hrb hbc hcd hde he180 hw4
  | 2 => exact checkOrbitRepG_sound guard hguard keys buckets pt st 72 hpt h2 hrb hbc hcd hde he180 hw4
  | 3 => exact checkOrbitRepG_sound guard hguard keys buckets pt st 108 hpt h3 hrb hbc hcd hde he180 hw4
  | 4 => exact checkOrbitRepG_sound guard hguard keys buckets pt st 144 hpt h4 hrb hbc hcd hde he180 hw4
  | n + 5 => omega

/-! ### Main End-to-End Parameterized Sector Completeness Theorems (`d ≥ 3, 4, 5, 6`) -/

theorem execFwd_rec_ltR (nDet : Nat) (sec : Sector) (ops : List Op) (hwf : ∀ op ∈ ops, op.wfR nDet)
    (ms : List Nat) (st rec : Nat) (hrec : rec < 2 ^ nDet) :
    (execFwd sec ops ms st rec).2 < 2 ^ nDet := by
  have hstep : ∀ (op : Op) (hop : op.wfR nDet) (s r : Nat), r < 2 ^ nDet → (stepOp sec op s r).2 < 2 ^ nDet := by
    intro op hop s r hr
    cases op with
    | cnot _ _ _ => cases sec <;> exact hr
    | prepX _ _ | prepZ _ _ | idle _ _ => exact hr
    | measX j bit _ =>
      cases sec
      · exact hr
      · simp only [stepOp]
        split
        · have hbit : (1 : Nat) <<< bit < 2 ^ nDet := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hop.2
          exact Nat.xor_lt_two_pow hr hbit
        · exact hr
    | measZ j bit _ =>
      cases sec
      · simp only [stepOp]
        split
        · have hbit : (1 : Nat) <<< bit < 2 ^ nDet := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hop.2
          exact Nat.xor_lt_two_pow hr hbit
        · exact hr
      · exact hr
  induction ops generalizing ms st rec with
  | nil => exact hrec
  | cons op ops ih =>
    have hop : op.wfR nDet := hwf op (List.mem_cons_self ..)
    have hops : ∀ o ∈ ops, o.wfR nDet := fun o ho => hwf o (List.mem_cons_of_mem op ho)
    cases ms with
    | nil => exact ih hops [] _ _ (hstep op hop st rec hrec)
    | cons m ms =>
      simp only [execFwd]
      apply ih hops ms
      unfold stepWithMask
      cases opFaultBefore op
      · exact hstep op hop st rec hrec
      · exact hstep op hop (st ^^^ m) rec hrec

private theorem coarsePartR_filter_nonzero (nTemp : Nat) (sigs : List Nat) :
    coarsePartR nTemp (xorList (sigs.filter (fun s => coarsePartR nTemp s != 0))) =
    coarsePartR nTemp (xorList sigs) := by
  induction sigs with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.filter_cons, xorList_cons, coarsePartR_xor]
    cases hc : (coarsePartR nTemp s != 0)
    · have hc0 : coarsePartR nTemp s = 0 := by simpa using hc
      simp [hc0, ih]
    · simp [xorList_cons, coarsePartR_xor, ih]

private theorem xor5_c12 (a b c d : Nat) : a ^^^ a ^^^ b ^^^ c ^^^ d = b ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c13 (a b c d : Nat) : a ^^^ b ^^^ a ^^^ c ^^^ d = b ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c14 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ a ^^^ d = b ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c15 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ d ^^^ a = b ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c23 (a b c d : Nat) : a ^^^ b ^^^ b ^^^ c ^^^ d = a ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c24 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ b ^^^ d = a ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c25 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ d ^^^ b = a ^^^ c ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c34 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ c ^^^ d = a ^^^ b ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c35 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ d ^^^ c = a ^^^ b ^^^ d := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
private theorem xor5_c45 (a b c d : Nat) : a ^^^ b ^^^ c ^^^ d ^^^ d = a ^^^ b ^^^ c := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

private theorem no_dup_in_five_bad {keys : Vec180 Nat} {pt : PairTrie}
    (hpt : checkPairTrie keys pt = true)
    {i1 i2 i3 i4 i5 : Nat}
    (h1 : i1 < 180) (h2 : i2 < 180) (h3 : i3 < 180) (h4 : i4 < 180) (h5 : i5 < 180)
    (hsyn : synPart (keys.get i1) ^^^ synPart (keys.get i2) ^^^ synPart (keys.get i3) ^^^
            synPart (keys.get i4) ^^^ synPart (keys.get i5) = 0)
    (hobs : obsPart (keys.get i1) ^^^ obsPart (keys.get i2) ^^^ obsPart (keys.get i3) ^^^
            obsPart (keys.get i4) ^^^ obsPart (keys.get i5) ≠ 0) :
    i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i1 ≠ i5 ∧
    i2 ≠ i3 ∧ i2 ≠ i4 ∧ i2 ≠ i5 ∧
    i3 ≠ i4 ∧ i3 ≠ i5 ∧ i4 ≠ i5 := by
  have kill3 : ∀ {a b c : Nat}, a < 180 → b < 180 → c < 180 →
      synPart (keys.get a) ^^^ synPart (keys.get b) ^^^ synPart (keys.get c) = 0 →
      obsPart (keys.get a) ^^^ obsPart (keys.get b) ^^^ obsPart (keys.get c) ≠ 0 → False := by
    intro a b c ha hb hc hs ho
    have h0 := checkPairTrie_no_bad_le4 keys pt hpt [a, b, c] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      (by simpa [xorList_cons, xorList_nil, synPart_xor, Nat.xor_assoc] using hs)
    apply ho
    simpa [xorList_cons, xorList_nil, obsPart_xor, Nat.xor_assoc] using h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq; rw [xor5_c12] at hsyn hobs; exact kill3 h3 h4 h5 hsyn hobs
  · intro heq; subst heq; rw [xor5_c13] at hsyn hobs; exact kill3 h2 h4 h5 hsyn hobs
  · intro heq; subst heq; rw [xor5_c14] at hsyn hobs; exact kill3 h2 h3 h5 hsyn hobs
  · intro heq; subst heq; rw [xor5_c15] at hsyn hobs; exact kill3 h2 h3 h4 hsyn hobs
  · intro heq; subst heq; rw [xor5_c23] at hsyn hobs; exact kill3 h1 h4 h5 hsyn hobs
  · intro heq; subst heq; rw [xor5_c24] at hsyn hobs; exact kill3 h1 h3 h5 hsyn hobs
  · intro heq; subst heq; rw [xor5_c25] at hsyn hobs; exact kill3 h1 h3 h4 hsyn hobs
  · intro heq; subst heq; rw [xor5_c34] at hsyn hobs; exact kill3 h1 h2 h5 hsyn hobs
  · intro heq; subst heq; rw [xor5_c35] at hsyn hobs; exact kill3 h1 h2 h4 hsyn hobs
  · intro heq; subst heq; rw [xor5_c45] at hsyn hobs; exact kill3 h1 h2 h3 hsyn hobs

/-- Helper extracting coarse index list from any catalogue-covered list of signatures. -/
private theorem extract_coarse_idxs (nTemp : Nat) (keys : Vec180 Nat) (l : List Nat)
    (hl : ∀ s ∈ l, ∃ i < 180, coarsePartR nTemp s = keys.get i) :
    ∃ idxs : List Nat, idxs.length = l.length ∧ (∀ i ∈ idxs, i < 180) ∧
      coarsePartR nTemp (xorList l) = xorList (idxs.map keys.get) := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ hm => absurd hm List.not_mem_nil, coarsePartR_zero nTemp⟩
  | cons s ss ih =>
    obtain ⟨i, hi, hci⟩ := hl s (List.mem_cons_self ..)
    obtain ⟨idxs, hilen, hibnd, hixor⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem s hx))
    exact ⟨i :: idxs, by simp [hilen],
      fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hi; exact hibnd x hx',
      by simp [xorList_cons, coarsePartR_xor, hci, hixor]⟩

/-- **Parameterized Master Sector Completeness Theorem (Circuit Distance ≥ 6):**
    Works for ANY round count `R` (`nTemp = 36 * (R + 1)`, `nDet = nTemp + 36`) and any
    sound dual-parity guard (`guards256` for `R = 3, 6`; `guards512` for `R = 12`). -/
theorem sector_distance_ge_6_R (nTemp : Nat) (guard : Nat → List (List Nat) → Bool)
    (hguard : ∀ dual g1 g2 g3 g4 g5, guard dual [g1, g2, g3, g4, g5] = true →
      ∀ {t1 t2 t3 t4 t5}, t1 ∈ g1 → t2 ∈ g2 → t3 ∈ g3 → t4 ∈ g4 → t5 ∈ g5 →
        t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5 ≠ 0)
    (sec : Sector) (ops : List Op) (hwf : ∀ op ∈ ops, op.wfR (nTemp + 36))
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (pt : PairTrie) (st : SepTrie)
    (hcat : bwdCheckCatalogueR nTemp sec ops keys buckets kt = true)
    (hpt : checkPairTrie keys pt = true)
    (symX : BucketSym keys buckets) (hsymX : symX.perm = permTorusX)
    (symY : BucketSym keys buckets) (hsymY : symY.perm = permTorusY)
    (h0 : checkOrbitRepG guard keys buckets pt st 0 = true)
    (h1 : checkOrbitRepG guard keys buckets pt st 36 = true)
    (h2 : checkOrbitRepG guard keys buckets pt st 72 = true)
    (h3 : checkOrbitRepG guard keys buckets pt st 108 = true)
    (h4 : checkOrbitRepG guard keys buckets pt st 144 = true)
    (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDetR (nTemp + 36) res.2 = 0 →
    (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) = 0 := by
  intro res hdet
  have hrec_lt : res.2 < 2 ^ (nTemp + 36) :=
    execFwd_rec_ltR (nTemp + 36) sec ops hwf (List.zipWith (opFaultMask sec) ops hist) 0 0 (Nat.pow_pos (by omega))
  have hrec0 : res.2 = 0 := (sparsifyDetR_eq_zero_iff (nTemp + 36) res.2 hrec_lt).mp hdet
  have hbwd := fwd_eq_bwd_history sec ops hwf (List.zipWith (opFaultMask sec) ops hist) (initSensR (nTemp + 36) sec) 0 0
  rw [evalSens_zero, Nat.zero_xor, Nat.zero_xor] at hbwd
  have hpack := evalSens_initSensR_eq_packSigR (nTemp + 36) sec res.1 res.2 hrec_lt
  have hsig_eq : packSigR (nTemp + 36) sec res.1 res.2 =
      (bwdEvalHistory sec ops (List.zipWith (opFaultMask sec) ops hist) (initSensR (nTemp + 36) sec)).2 := by
    rw [← hpack]; exact hbwd
  obtain ⟨sigs, hlen, hxor_sigs, hmem_sigs⟩ :=
    bwdCheckCatalogueR_extract nTemp sec ops hwf keys buckets kt hcat hist
  have hpack_xor : packSigR (nTemp + 36) sec res.1 res.2 = xorList sigs := hsig_eq.trans hxor_sigs.symm
  have ⟨htemp0, hsyn0⟩ := packSigR_raw_zero nTemp sec res.1 res.2 hrec_lt hrec0
  rw [hpack_xor] at htemp0 hsyn0
  by_cases hobs_eq : (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) = 0
  · exact hobs_eq
  · exfalso
    have hobs_ne : (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) ≠ 0 := hobs_eq
    have hobs_ne' : obsPart (coarsePartR nTemp (xorList sigs)) ≠ 0 := by
      rw [← hpack_xor, packSigR_obs]; exact hobs_ne
    let nz := sigs.filter (fun s => coarsePartR nTemp s != 0)
    have hnz_coarse : coarsePartR nTemp (xorList nz) = coarsePartR nTemp (xorList sigs) :=
      coarsePartR_filter_nonzero nTemp sigs
    have hnz_len : nz.length ≤ 5 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans hlen hw)
    have hnz_mem : ∀ s ∈ nz, ∃ i < 180, coarsePartR nTemp s = keys.get i ∧ tempPartR nTemp s ∈ buckets.get i := by
      intro s hs
      have ⟨hs_in, hs_nz⟩ := List.mem_filter.mp hs
      rcases hmem_sigs s hs_in with hc0 | hex
      · simp [hc0] at hs_nz
      · exact hex
    by_cases hle4 : nz.length ≤ 4
    · obtain ⟨idxs, hid_len, hid_bnd, hid_xor⟩ :=
        extract_coarse_idxs nTemp keys nz (fun s hs => let ⟨i, hi, hc, _⟩ := hnz_mem s hs; ⟨i, hi, hc⟩)
      rw [← hnz_coarse, hid_xor] at hsyn0 hobs_ne'
      exact hobs_ne' (checkPairTrie_no_bad_le4 keys pt hpt idxs (hid_len ▸ hle4) hid_bnd hsyn0)
    · have hnz5 : nz.length = 5 := by omega
      have hsigs5 : sigs.length = 5 := by
        have h1 : nz.length ≤ sigs.length := List.length_filter_le _ _
        omega
      have hfilter_eq : nz = sigs := by
        have hall : ∀ l : List Nat, ∀ p : Nat → Bool, (l.filter p).length = l.length → l.filter p = l := by
          intro l p
          induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hl
            simp only [List.filter_cons, List.length_cons] at hl ⊢
            cases hpx : p x
            · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hl
              have := List.length_filter_le p xs
              omega
            · simp only [hpx, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hl ⊢
              rw [ih hl]
        exact hall sigs _ (hnz5.trans hsigs5.symm)
      match sigs with
      | [s1, s2, s3, s4, s5] =>
        have hmem5 : ∀ s ∈ [s1, s2, s3, s4, s5],
            ∃ i < 180, coarsePartR nTemp s = keys.get i ∧ tempPartR nTemp s ∈ buckets.get i := by
          intro s hs; apply hnz_mem; rw [hfilter_eq]; exact hs
        obtain ⟨i1, hi1, hc1, ht1⟩ := hmem5 s1 (by simp)
        obtain ⟨i2, hi2, hc2, ht2⟩ := hmem5 s2 (by simp)
        obtain ⟨i3, hi3, hc3, ht3⟩ := hmem5 s3 (by simp)
        obtain ⟨i4, hi4, hc4, ht4⟩ := hmem5 s4 (by simp)
        obtain ⟨i5, hi5, hc5, ht5⟩ := hmem5 s5 (by simp)
        have hsyn5 : synPart (keys.get i1) ^^^ synPart (keys.get i2) ^^^ synPart (keys.get i3) ^^^
                     synPart (keys.get i4) ^^^ synPart (keys.get i5) = 0 := by
          simp only [xorList_cons, xorList_nil, Nat.xor_zero, coarsePartR_xor, synPart_xor,
            hc1, hc2, hc3, hc4, hc5] at hsyn0
          simpa [Nat.xor_assoc] using hsyn0
        have hobs5 : obsPart (keys.get i1) ^^^ obsPart (keys.get i2) ^^^ obsPart (keys.get i3) ^^^
                     obsPart (keys.get i4) ^^^ obsPart (keys.get i5) ≠ 0 := by
          simp only [xorList_cons, xorList_nil, Nat.xor_zero, coarsePartR_xor, obsPart_xor,
            hc1, hc2, hc3, hc4, hc5] at hobs_ne'
          simpa [Nat.xor_assoc] using hobs_ne'
        have htemp5 : tempPartR nTemp s1 ^^^ tempPartR nTemp s2 ^^^ tempPartR nTemp s3 ^^^
                      tempPartR nTemp s4 ^^^ tempPartR nTemp s5 = 0 := by
          simp only [xorList_cons, xorList_nil, Nat.xor_zero, tempPartR_xor] at htemp0
          simpa [Nat.xor_assoc] using htemp0
        obtain ⟨n12, n13, n14, n15, n23, n24, n25, n34, n35, n45⟩ :=
          no_dup_in_five_bad hpt hi1 hi2 hi3 hi4 hi5 hsyn5 hobs5
        exact no_bad5_of_orbit_repsG guard hguard hpt symX hsymX symY hsymY h0 h1 h2 h3 h4
          ⟨hi1, hi2, hi3, hi4, hi5, n12, n13, n14, n15, n23, n24, n25, n34, n35, n45,
            hsyn5, hobs5, tempPartR nTemp s1, ht1, tempPartR nTemp s2, ht2, tempPartR nTemp s3, ht3,
            tempPartR nTemp s4, ht4, tempPartR nTemp s5, ht5, htemp5⟩
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hsigs5

/-- 6-round specialization (`nTemp = 252`, `guards256`), preserving exact Week-1 signature. -/
theorem sector_distance_ge_6 (sec : Sector) (ops : List Op) (hwf : ∀ op ∈ ops, op.wf)
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (pt : PairTrie) (st : SepTrie)
    (hcat : bwdCheckCatalogue sec ops keys buckets kt = true)
    (hpt : checkPairTrie keys pt = true)
    (symX : BucketSym keys buckets) (hsymX : symX.perm = permTorusX)
    (symY : BucketSym keys buckets) (hsymY : symY.perm = permTorusY)
    (h0 : checkOrbitRep keys buckets pt st 0 = true)
    (h1 : checkOrbitRep keys buckets pt st 36 = true)
    (h2 : checkOrbitRep keys buckets pt st 72 = true)
    (h3 : checkOrbitRep keys buckets pt st 108 = true)
    (h4 : checkOrbitRep keys buckets pt st 144 = true)
    (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDet res.2 = 0 →
    (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) = 0 :=
  sector_distance_ge_6_R 252 guards256 guards256_excludes_five sec ops hwf keys buckets kt pt st
    hcat hpt symX hsymX symY hsymY h0 h1 h2 h3 h4 hist hw

/-- **Sector Lower Bound `d ≥ 5`** (for hook-error schedules with `d_circ = 5`):
    Purely from `bwdCheckCatalogueR` + `checkPairTrie` (zero orbit scan needed). -/
theorem sector_distance_ge_5_R (nTemp : Nat) (sec : Sector) (ops : List Op)
    (hwf : ∀ op ∈ ops, op.wfR (nTemp + 36))
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie) (pt : PairTrie)
    (hcat : bwdCheckCatalogueR nTemp sec ops keys buckets kt = true)
    (hpt : checkPairTrie keys pt = true)
    (hist : List PhysFault) (hw : physWeight hist ≤ 4) :
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDetR (nTemp + 36) res.2 = 0 →
    (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) = 0 := by
  intro res hdet
  have hrec_lt : res.2 < 2 ^ (nTemp + 36) :=
    execFwd_rec_ltR (nTemp + 36) sec ops hwf (List.zipWith (opFaultMask sec) ops hist) 0 0 (Nat.pow_pos (by omega))
  have hrec0 : res.2 = 0 := (sparsifyDetR_eq_zero_iff (nTemp + 36) res.2 hrec_lt).mp hdet
  have hbwd := fwd_eq_bwd_history sec ops hwf (List.zipWith (opFaultMask sec) ops hist) (initSensR (nTemp + 36) sec) 0 0
  rw [evalSens_zero, Nat.zero_xor, Nat.zero_xor] at hbwd
  have hpack := evalSens_initSensR_eq_packSigR (nTemp + 36) sec res.1 res.2 hrec_lt
  obtain ⟨sigs, hlen, hxor_sigs, hmem_sigs⟩ :=
    bwdCheckCatalogueR_extract nTemp sec ops hwf keys buckets kt hcat hist
  have hpack_xor : packSigR (nTemp + 36) sec res.1 res.2 = xorList sigs :=
    (hpack.symm.trans hbwd).trans hxor_sigs.symm
  have ⟨_, hsyn0⟩ := packSigR_raw_zero nTemp sec res.1 res.2 hrec_lt hrec0
  rw [hpack_xor] at hsyn0
  let nz := sigs.filter (fun s => coarsePartR nTemp s != 0)
  have hnz_coarse : coarsePartR nTemp (xorList nz) = coarsePartR nTemp (xorList sigs) :=
    coarsePartR_filter_nonzero nTemp sigs
  have hnz_len : nz.length ≤ 4 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans hlen hw)
  have hnz_mem : ∀ s ∈ nz, ∃ i < 180, coarsePartR nTemp s = keys.get i := by
    intro s hs
    have ⟨hs_in, hs_nz⟩ := List.mem_filter.mp hs
    rcases hmem_sigs s hs_in with hc0 | ⟨i, hi, hc, _⟩
    · simp [hc0] at hs_nz
    · exact ⟨i, hi, hc⟩
  obtain ⟨idxs, hid_len, hid_bnd, hid_xor⟩ := extract_coarse_idxs nTemp keys nz hnz_mem
  rw [← hnz_coarse, hid_xor] at hsyn0
  have hobs0 := checkPairTrie_no_bad_le4 keys pt hpt idxs (hid_len ▸ hnz_len) hid_bnd hsyn0
  rw [← hid_xor, hnz_coarse, ← hpack_xor, packSigR_obs] at hobs0
  exact hobs0

/-- Fast kernel checker for `no coarse bad subset of weight ≤ 2`:
    every single key `i < 180` has `synPart = 0 → obsPart = 0`, and every pair
    `i < j < 180` has `synPart i = synPart j → obsPart i = obsPart j`. -/
def checkNoBadLe2 (keys : Vec180 Nat) : Bool :=
  allRange 180 (fun i =>
    let ki := keys.get i
    (if synPart ki == 0 then obsPart ki == 0 else true) &&
    allBetween (i + 1) 180 (fun j =>
      let kj := keys.get j
      if synPart ki == synPart kj then obsPart ki == obsPart kj else true))

/-- Fast kernel checker for `no coarse bad subset of weight ≤ 3` using a 180-entry
    singleton syndrome trie `synTrie : KeyTrie` mapping `synPart (keys.get i) ↦ obsPart (keys.get i)`. -/
def checkNoBadLe3 (keys : Vec180 Nat) (synTrie : KeyTrie) : Bool :=
  (match synTrie.lookup 0 with | some o => o == 0 | none => false) &&
  allRange 180 (fun i =>
    let ki := keys.get i
    match synTrie.lookup (synPart ki) with
    | some o => o == obsPart ki
    | none => false) &&
  allRange 180 (fun i =>
    let si := synPart (keys.get i)
    let oi := obsPart (keys.get i)
    allBetween (i + 1) 180 fun j =>
      let sj := synPart (keys.get j)
      let oj := obsPart (keys.get j)
      match synTrie.lookup (si ^^^ sj) with
      | none => true
      | some o => o == (oi ^^^ oj))

/-- **Sector Lower Bound `d ≥ 3`** (exact lower bound for `comparisonD3Schedule`). -/
theorem sector_distance_ge_3_R (nTemp : Nat) (sec : Sector) (ops : List Op)
    (hwf : ∀ op ∈ ops, op.wfR (nTemp + 36))
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie)
    (hcat : bwdCheckCatalogueR nTemp sec ops keys buckets kt = true)
    (hle2 : checkNoBadLe2 keys = true)
    (hist : List PhysFault) (hw : physWeight hist ≤ 2) :
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDetR (nTemp + 36) res.2 = 0 →
    (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) = 0 := by
  intro res hdet
  have hrec_lt : res.2 < 2 ^ (nTemp + 36) :=
    execFwd_rec_ltR (nTemp + 36) sec ops hwf (List.zipWith (opFaultMask sec) ops hist) 0 0 (Nat.pow_pos (by omega))
  have hrec0 : res.2 = 0 := (sparsifyDetR_eq_zero_iff (nTemp + 36) res.2 hrec_lt).mp hdet
  have hbwd := fwd_eq_bwd_history sec ops hwf (List.zipWith (opFaultMask sec) ops hist) (initSensR (nTemp + 36) sec) 0 0
  rw [evalSens_zero, Nat.zero_xor, Nat.zero_xor] at hbwd
  have hpack := evalSens_initSensR_eq_packSigR (nTemp + 36) sec res.1 res.2 hrec_lt
  obtain ⟨sigs, hlen, hxor_sigs, hmem_sigs⟩ :=
    bwdCheckCatalogueR_extract nTemp sec ops hwf keys buckets kt hcat hist
  have hpack_xor : packSigR (nTemp + 36) sec res.1 res.2 = xorList sigs :=
    (hpack.symm.trans hbwd).trans hxor_sigs.symm
  have ⟨_, hsyn0⟩ := packSigR_raw_zero nTemp sec res.1 res.2 hrec_lt hrec0
  rw [hpack_xor] at hsyn0
  let nz := sigs.filter (fun s => coarsePartR nTemp s != 0)
  have hnz_coarse : coarsePartR nTemp (xorList nz) = coarsePartR nTemp (xorList sigs) :=
    coarsePartR_filter_nonzero nTemp sigs
  have hnz_len : nz.length ≤ 2 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans hlen hw)
  have hnz_mem : ∀ s ∈ nz, ∃ i < 180, coarsePartR nTemp s = keys.get i := by
    intro s hs
    have ⟨hs_in, hs_nz⟩ := List.mem_filter.mp hs
    rcases hmem_sigs s hs_in with hc0 | ⟨i, hi, hc, _⟩
    · simp [hc0] at hs_nz
    · exact ⟨i, hi, hc⟩
  obtain ⟨idxs, hid_len, hid_bnd, hid_xor⟩ := extract_coarse_idxs nTemp keys nz hnz_mem
  rw [← hnz_coarse, hid_xor] at hsyn0
  have hobs0 : obsPart (xorList (idxs.map keys.get)) = 0 := by
    have hlen2 : idxs.length ≤ 2 := hid_len ▸ hnz_len
    match idxs with
    | [] => simp [xorList, obsPart_zero]
    | [a] =>
      have ha : a < 180 := hid_bnd a (by simp)
      simp only [List.map, xorList_cons, xorList_nil, Nat.xor_zero] at hsyn0 ⊢
      have hchk := allRange_sound 180 _ hle2 a ha
      simp only [Bool.and_eq_true] at hchk
      have h1 := hchk.1
      simp only [hsyn0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h1
      exact h1
    | [a, b] =>
      have ha : a < 180 := hid_bnd a (by simp)
      have hb : b < 180 := hid_bnd b (by simp)
      simp only [List.map, xorList_cons, xorList_nil, Nat.xor_zero, synPart_xor, obsPart_xor] at hsyn0 ⊢
      have hseq : synPart (keys.get a) = synPart (keys.get b) := nat_xor_eq_zero_iff hsyn0
      by_cases hab : a = b
      · subst hab; exact Nat.xor_self _
      · by_cases hlt : a < b
        · have hchk := allRange_sound 180 _ hle2 a ha
          simp only [Bool.and_eq_true] at hchk
          have hp := allBetween_sound (a + 1) 180 _ hchk.2 b hlt hb
          simp only [hseq, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hp
          rw [hp, Nat.xor_self]
        · have hlt' : b < a := by omega
          have hchk := allRange_sound 180 _ hle2 b hb
          simp only [Bool.and_eq_true] at hchk
          have hp := allBetween_sound (b + 1) 180 _ hchk.2 a hlt' ha
          simp only [hseq.symm, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hp
          rw [hp, Nat.xor_self]
    | _ :: _ :: _ :: _ => simp at hlen2
  rw [← hid_xor, hnz_coarse, ← hpack_xor, packSigR_obs] at hobs0
  exact hobs0

/-- **Sector Lower Bound `d ≥ 4`** (exact lower bound for `hookD4Schedule`). -/
theorem sector_distance_ge_4_R (nTemp : Nat) (sec : Sector) (ops : List Op)
    (hwf : ∀ op ∈ ops, op.wfR (nTemp + 36))
    (keys : Vec180 Nat) (buckets : Vec180 (List Nat)) (kt : KeyTrie) (synTrie : KeyTrie)
    (hcat : bwdCheckCatalogueR nTemp sec ops keys buckets kt = true)
    (hle3 : checkNoBadLe3 keys synTrie = true)
    (hist : List PhysFault) (hw : physWeight hist ≤ 3) :
    let res := execFwd sec ops (List.zipWith (opFaultMask sec) ops hist) 0 0
    sparsifyDetR (nTemp + 36) res.2 = 0 →
    (match sec with | .X => lzLogical res.1 | .Z => lxLogical res.1) = 0 := by
  intro res hdet
  have hrec_lt : res.2 < 2 ^ (nTemp + 36) :=
    execFwd_rec_ltR (nTemp + 36) sec ops hwf (List.zipWith (opFaultMask sec) ops hist) 0 0 (Nat.pow_pos (by omega))
  have hrec0 : res.2 = 0 := (sparsifyDetR_eq_zero_iff (nTemp + 36) res.2 hrec_lt).mp hdet
  have hbwd := fwd_eq_bwd_history sec ops hwf (List.zipWith (opFaultMask sec) ops hist) (initSensR (nTemp + 36) sec) 0 0
  rw [evalSens_zero, Nat.zero_xor, Nat.zero_xor] at hbwd
  have hpack := evalSens_initSensR_eq_packSigR (nTemp + 36) sec res.1 res.2 hrec_lt
  obtain ⟨sigs, hlen, hxor_sigs, hmem_sigs⟩ :=
    bwdCheckCatalogueR_extract nTemp sec ops hwf keys buckets kt hcat hist
  have hpack_xor : packSigR (nTemp + 36) sec res.1 res.2 = xorList sigs :=
    (hpack.symm.trans hbwd).trans hxor_sigs.symm
  have ⟨_, hsyn0⟩ := packSigR_raw_zero nTemp sec res.1 res.2 hrec_lt hrec0
  rw [hpack_xor] at hsyn0
  let nz := sigs.filter (fun s => coarsePartR nTemp s != 0)
  have hnz_coarse : coarsePartR nTemp (xorList nz) = coarsePartR nTemp (xorList sigs) :=
    coarsePartR_filter_nonzero nTemp sigs
  have hnz_len : nz.length ≤ 3 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans hlen hw)
  have hnz_mem : ∀ s ∈ nz, ∃ i < 180, coarsePartR nTemp s = keys.get i := by
    intro s hs
    have ⟨hs_in, hs_nz⟩ := List.mem_filter.mp hs
    rcases hmem_sigs s hs_in with hc0 | ⟨i, hi, hc, _⟩
    · simp [hc0] at hs_nz
    · exact ⟨i, hi, hc⟩
  obtain ⟨idxs, hid_len, hid_bnd, hid_xor⟩ := extract_coarse_idxs nTemp keys nz hnz_mem
  rw [← hnz_coarse, hid_xor] at hsyn0
  unfold checkNoBadLe3 at hle3
  simp only [Bool.and_eq_true] at hle3
  rcases hle3 with ⟨⟨h0, h1⟩, h2⟩
  have hlu0 : synTrie.lookup 0 = some 0 := by
    cases hlu : synTrie.lookup 0 with
    | none => simp [hlu] at h0
    | some o => simp only [hlu, beq_iff_eq] at h0; rw [h0]
  have hlu1 : ∀ i < 180, synTrie.lookup (synPart (keys.get i)) = some (obsPart (keys.get i)) := by
    intro i hi
    have hi' := allRange_sound 180 _ h1 i hi
    cases hlu : synTrie.lookup (synPart (keys.get i)) with
    | none => simp [hlu] at hi'
    | some o => simp only [hlu, beq_iff_eq] at hi'; rw [hi']
  have hpair_ok : ∀ i j, i < 180 → j < 180 → ∀ o,
      synTrie.lookup (synPart (keys.get i) ^^^ synPart (keys.get j)) = some o →
      o = obsPart (keys.get i) ^^^ obsPart (keys.get j) := by
    intro i j hi hj o hlu
    by_cases hij : i = j
    · subst hij
      rw [Nat.xor_self, hlu0] at hlu
      cases hlu; exact (Nat.xor_self _).symm
    · by_cases hlt : i < j
      · have hp := allBetween_sound (i + 1) 180 _ (allRange_sound 180 _ h2 i hi) j hlt hj
        rw [hlu] at hp; exact beq_iff_eq.mp hp
      · have hlt' : j < i := by omega
        have hp := allBetween_sound (j + 1) 180 _ (allRange_sound 180 _ h2 j hj) i hlt' hi
        rw [Nat.xor_comm] at hlu; rw [hlu] at hp
        rw [Nat.xor_comm]; exact beq_iff_eq.mp hp
  have hobs0 : obsPart (xorList (idxs.map keys.get)) = 0 := by
    have hlen3 : idxs.length ≤ 3 := hid_len ▸ hnz_len
    match idxs with
    | [] => simp [xorList, obsPart_zero]
    | [a] =>
      have ha := hid_bnd a (by simp)
      simp only [List.map, xorList_cons, xorList_nil, Nat.xor_zero] at hsyn0 ⊢
      have hA := hlu1 a ha
      rw [hsyn0, hlu0] at hA
      exact (Option.some.inj hA).symm
    | [a, b] =>
      have ha := hid_bnd a (by simp)
      have hb := hid_bnd b (by simp)
      simp only [List.map, xorList_cons, xorList_nil, Nat.xor_zero, synPart_xor, obsPart_xor] at hsyn0 ⊢
      have heq := hpair_ok a b ha hb 0 (by rw [hsyn0]; exact hlu0)
      exact heq.symm
    | [a, b, c] =>
      have ha := hid_bnd a (by simp)
      have hb := hid_bnd b (by simp)
      have hc := hid_bnd c (by simp)
      simp only [List.map, xorList_cons, xorList_nil, Nat.xor_zero, synPart_xor, obsPart_xor] at hsyn0 ⊢
      have hseq : synPart (keys.get b) ^^^ synPart (keys.get c) = synPart (keys.get a) := by
        exact (nat_xor_eq_zero_iff hsyn0).symm
      have heq := hpair_ok b c hb hc (obsPart (keys.get a)) (by rw [hseq]; exact hlu1 a ha)
      rw [heq, Nat.xor_self]
    | _ :: _ :: _ :: _ :: _ => simp at hlen3
  rw [← hid_xor, hnz_coarse, ← hpack_xor, packSigR_obs] at hobs0
  exact hobs0

end BB72CircuitDistance
