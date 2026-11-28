"""Generate kernel-checked Lean 4 certificate + full-sector completeness proofs
for IBM's pinned sbravyi/BivariateBicycleCodes@fa77e33 BB72 6-round circuit:
  - BB72CircuitDistance/SectorXCert.lean  (X-error sector / Z-basis memory)
  - BB72CircuitDistance/SectorZCert.lean  (Z-error sector / X-basis memory)
Zero sorry, zero native_decide, zero external signature axioms.
"""
from __future__ import annotations

import sys
from itertools import combinations
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import day1_day2_audit as A
import gen_bb72_code as G


def hash12(x: int) -> int:
    return ((x * 2654435769) >> 24) & 4095


def hash_tuple5(r: int, b: int, c: int, d: int, e: int) -> int:
    h = r * 31 + b * 131 + c * 521 + d * 2053 + e * 8209
    return ((h * 2654435769) >> 24) & 4095


def shift_check_x(s: int) -> int:
    return ((s & ((1 << 30) - 1)) << 6) ^ ((s >> 30) & 63)


def shift_check_y(s: int) -> int:
    m_lo = sum(0x1F << (6 * x) for x in range(6))
    m_hi = sum(0x20 << (6 * x) for x in range(6))
    return ((s & m_lo) << 1) ^ ((s & m_hi) >> 5)


MASK252_X_LO = sum(((1 << 30) - 1) << (36 * c) for c in range(7))
MASK252_X_HI = sum((63 << 30) << (36 * c) for c in range(7))
MASK252_Y_LO = sum(sum(0x1F << (6 * x) for x in range(6)) << (36 * c) for c in range(7))
MASK252_Y_HI = sum(sum(0x20 << (6 * x) for x in range(6)) << (36 * c) for c in range(7))


def shift_temp_x(t: int) -> int:
    return ((t & MASK252_X_LO) << 6) ^ ((t & MASK252_X_HI) >> 30)


def shift_temp_y(t: int) -> int:
    return ((t & MASK252_Y_LO) << 1) ^ ((t & MASK252_Y_HI) >> 5)


def trans_data(dx: int, dy: int, e: int) -> int:
    out = 0
    for q in range(72):
        if (e >> q) & 1:
            out |= 1 << A.translate_qubit(q, dx, dy)
    return out


def obs_of(L: list[int], e: int) -> int:
    return sum(((e & r).bit_count() & 1) << i for i, r in enumerate(L))


def apply_mat_cols(cols: list[int], v: int) -> int:
    out = 0
    for i, c in enumerate(cols):
        if (v >> i) & 1:
            out ^= c
    return out


def compute_mn(H_stab, L_stab, H_opp, L_opp, dx, dy):
    _, i_o, _, W = G.build_decomp(H_stab, L_stab, H_opp, L_opp)
    M_cols = [obs_of(L_opp, trans_data(dx, dy, L_stab[a])) for a in range(12)]
    N_cols = [0] * 36
    for k, chk in enumerate(i_o):
        N_cols[chk] = obs_of(L_opp, trans_data(dx, dy, W[k]))
    M_mat = np.array([[(M_cols[col] >> row) & 1 for col in range(12)] for row in range(12)], dtype=int)
    Minv_mat = G.gf2_inv(M_mat)
    Minv_cols = [sum(int(Minv_mat[row, col]) << row for row in range(12)) for col in range(12)]
    return M_cols, Minv_cols, N_cols


def fmt_vec16(items: list[str], indent: str = "  ") -> str:
    assert len(items) == 16
    return "⟨" + ", ".join(items) + "⟩"


def fmt_vec180(items: list[str], default: str) -> str:
    padded = list(items) + [default] * (192 - len(items))
    blocks = []
    for b in range(12):
        chunk = padded[16 * b : 16 * (b + 1)]
        blocks.append("  " + fmt_vec16(chunk))
    return "⟨\n" + ",\n".join(blocks) + "\n⟩"


def fmt_trie12_split(buckets: list[list[str]], prefix: str, entry_ty: str, empty_name: str, empty256_name: str) -> str:
    """Emit a 4096-bucket Trie12 split into up to 256 small `Vec16` definitions
    so Lean's elaborator processes it in O(N) time without single-expression blowup."""
    assert len(buckets) == 4096
    defs: list[str] = []
    top_refs: list[str] = []
    for i in range(16):
        mid_refs: list[str] = []
        any_mid = False
        for j in range(16):
            leaves: list[str] = []
            any_leaf = False
            for k in range(16):
                idx = (i << 8) | (j << 4) | k
                entries = buckets[idx]
                if entries:
                    any_leaf = True
                    any_mid = True
                    leaves.append("[" + ", ".join(entries) + "]")
                else:
                    leaves.append("[]")
            if any_leaf:
                dname = f"{prefix}_{i}_{j}"
                defs.append(f"private def {dname} : Vec16 (List {entry_ty}) := ⟨" + ", ".join(leaves) + "⟩")
                mid_refs.append(dname)
            else:
                mid_refs.append(empty_name)
        if any_mid:
            tname = f"{prefix}_{i}"
            defs.append(f"private def {tname} : Vec16 (Vec16 (List {entry_ty})) := ⟨" + ", ".join(mid_refs) + "⟩")
            top_refs.append(tname)
        else:
            top_refs.append(empty256_name)
    defs.append(f"def {prefix} : Trie12 (List {entry_ty}) := ⟨" + ", ".join(top_refs) + "⟩")
    return "\n".join(defs)


def generate_sector(sector: str):
    is_x = sector == "X"
    lx, lz = A.css_logicals(A.HX_MASKS, A.HZ_MASKS, 72)
    locs, packed, ibm_cols = A.forward_ibm_exact(sector, 6, A.STANDARD_SCHED, lx, lz)

    H_stab, L_stab, H_opp, L_opp = (
        (A.HX_MASKS, lx, A.HZ_MASKS, lz) if is_x else (A.HZ_MASKS, lz, A.HX_MASKS, lx)
    )
    Mx, MxInv, Nx = compute_mn(H_stab, L_stab, H_opp, L_opp, 1, 0)
    My, MyInv, Ny = compute_mn(H_stab, L_stab, H_opp, L_opp, 0, 1)

    def shift_coarse_x(c48: int) -> int:
        s = c48 & ((1 << 36) - 1)
        o = c48 >> 36
        s2 = shift_check_x(s)
        o2 = apply_mat_cols(Mx, o) ^ apply_mat_cols(Nx, s)
        return (o2 << 36) | s2

    def shift_coarse_y(c48: int) -> int:
        s = c48 & ((1 << 36) - 1)
        o = c48 >> 36
        s2 = shift_check_y(s)
        o2 = apply_mat_cols(My, o) ^ apply_mat_cols(Ny, s)
        return (o2 << 36) | s2

    # Collect (coarse48 -> set of temp252) directly matching Lean's bit layout:
    # coarse48 = (obs12 << 36) | final_syn36
    # temp252  = raw_meas of cycles 0..6 (252 bits)
    groups: dict[int, set[int]] = {}
    for p, (_, obs) in zip(packed, ibm_cols):
        if p == 0:
            continue
        final_syn = (p >> 72) & ((1 << 36) - 1)
        obs12 = sum(1 << o for o in obs)
        c48 = (obs12 << 36) | final_syn
        temp252 = p >> 108
        assert temp252 < (1 << 252)
        if c48 != 0:
            groups.setdefault(c48, set()).add(temp252)

    assert len(groups) == 180

    # Partition the 180 keys into 5 orbits of size 36 ordered by (orbit, 6*x + y),
    # and align each bucket's element ordering with (shift_temp_x^x ∘ shift_temp_y^y)
    # so `listMapEq shiftTempX/Y` holds element-by-element in O(L) time!
    unseen = set(groups.keys())
    ordered_keys: list[int] = []
    ordered_buckets: list[list[int]] = []
    while unseen:
        rep = min(unseen)
        rep_bkt = sorted(groups[rep])
        cur_x = rep
        cur_bx = rep_bkt
        orb = []
        orb_bkts = []
        for x in range(6):
            cur_y = cur_x
            cur_by = cur_bx
            for y in range(6):
                assert cur_y in unseen, f"Orbit closure failed at ({x},{y})!"
                assert set(cur_by) == groups[cur_y], f"Bucket orbit mismatch at ({x},{y})!"
                orb.append(cur_y)
                orb_bkts.append(cur_by)
                unseen.remove(cur_y)
                cur_y = shift_coarse_y(cur_y)
                cur_by = [shift_temp_y(t) for t in cur_by]
            cur_x = shift_coarse_x(cur_x)
            cur_bx = [shift_temp_x(t) for t in cur_bx]
        assert len(orb) == 36
        ordered_keys.extend(orb)
        ordered_buckets.extend(orb_bkts)
    assert len(ordered_keys) == 180
    assert len(ordered_buckets) == 180

    # Sanity-check exact elementwise symmetry compatibility in Python!
    for i in range(180):
        ix = 36 * (i // 36) + 6 * (((i % 36) // 6 + 1) % 6) + ((i % 36) % 6)
        iy = 36 * (i // 36) + 6 * ((i % 36) // 6) + (((i % 36) % 6 + 1) % 6)
        assert ordered_keys[ix] == shift_coarse_x(ordered_keys[i])
        assert ordered_keys[iy] == shift_coarse_y(ordered_keys[i])
        assert [shift_temp_x(t) for t in ordered_buckets[i]] == ordered_buckets[ix]
        assert [shift_temp_y(t) for t in ordered_buckets[i]] == ordered_buckets[iy]

    # Build KeyTrie
    kt_buckets: list[list[str]] = [[] for _ in range(4096)]
    for i, k in enumerate(ordered_keys):
        kt_buckets[hash12(k)].append(f"({hex(k)}, {i})")

    # Build PairTrie
    syn_map: dict[int, tuple[int, list[tuple[int, int]]]] = {0: (0, [])}
    for i, k in enumerate(ordered_keys):
        s = k & ((1 << 36) - 1)
        o = k >> 36
        if s in syn_map:
            assert syn_map[s][0] == o
        else:
            syn_map[s] = (o, [])
    for i in range(180):
        si = ordered_keys[i] & ((1 << 36) - 1)
        oi = ordered_keys[i] >> 36
        for j in range(i + 1, 180):
            s = si ^ (ordered_keys[j] & ((1 << 36) - 1))
            o = oi ^ (ordered_keys[j] >> 36)
            if s in syn_map:
                assert syn_map[s][0] == o, "Weight <= 4 conflict!"
                syn_map[s][1].append((i, j))
            else:
                syn_map[s] = (o, [(i, j)])

    pt_buckets: list[list[str]] = [[] for _ in range(4096)]
    for s, (o, ps) in sorted(syn_map.items()):
        ps_str = "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"
        pt_buckets[hash12(s)].append(f"({hex(s)}, {hex(o)}, {ps_str})")

    # Find ALL hitting orbit-rep 5-tuples (r, b, c, d, e) with r in {0,36,72,108,144}, r < b < c < d < e < 180
    sep_entries: dict[tuple[int, int, int, int, int], int] = {}
    for r in (0, 36, 72, 108, 144):
        sr = ordered_keys[r] & ((1 << 36) - 1)
        or_ = ordered_keys[r] >> 36
        for b in range(r + 1, 180):
            sb = sr ^ (ordered_keys[b] & ((1 << 36) - 1))
            ob = or_ ^ (ordered_keys[b] >> 36)
            for c in range(b + 1, 180):
                s = sb ^ (ordered_keys[c] & ((1 << 36) - 1))
                q = ob ^ (ordered_keys[c] >> 36)
                hit = syn_map.get(s)
                if hit is None or hit[0] == q:
                    continue
                for d, e in hit[1]:
                    if c < d < e:
                        tup = (r, b, c, d, e)
                        if tup in sep_entries:
                            continue
                        bks = [ordered_buckets[idx] for idx in tup]
                        rows = []
                        base = 0
                        for g in bks:
                            rep_t = min(g)
                            base ^= rep_t
                            rows.extend(v ^ rep_t for v in g)
                        ep = A.echelon(rows)
                        res = A.reduced(base, ep)
                        assert res != 0, f"No dual separator for {tup}!"
                        dual = 1 << (res.bit_length() - 1)
                        for bit, row in sorted(ep.items()):
                            if (row & dual).bit_count() % 2:
                                dual ^= 1 << bit
                        vals = [{(v & dual).bit_count() % 2 for v in g} for g in bks]
                        assert all(len(v) == 1 for v in vals)
                        assert sum(next(iter(v)) for v in vals) % 2 == 1
                        sep_entries[tup] = dual

    print(f"Sector {sector}: {len(syn_map)} pair syndromes, {len(sep_entries)} orbit-rep dual separators!")

    st_buckets: list[list[str]] = [[] for _ in range(4096)]
    for (r, b, c, d, e), dual in sorted(sep_entries.items()):
        st_buckets[hash_tuple5(r, b, c, d, e)].append(
            f"(({r}, {b}, {c}, {d}, {e}), {hex(dual)})"
        )

    sec_ctor = "Sector.X" if is_x else "Sector.Z"
    obs_fn = "lzLogical" if is_x else "lxLogical"
    mod_name = f"Sector{sector}Cert"
    ns_name = f"Sector{sector}"

    # Build Lean module!
    def fmt_mat_fn(fn_name: str, cols: list[int], width: int) -> str:
        lines = [f"def {fn_name} (v : Nat) : Nat :="]
        terms = []
        for i, c in enumerate(cols):
            if c != 0:
                terms.append(f"  (if v.testBit {i} then {hex(c)} else 0)")
        if not terms:
            return f"def {fn_name} (_ : Nat) : Nat := 0"
        return "\n".join(lines) + "\n" + " ^^^\n".join(terms)

    lean_src = f'''/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Machine-checked Lean 4 circuit-distance completeness certificate for the
{sector}-error sector of IBM's pinned `sbravyi/BivariateBicycleCodes@fa77e33`
6-round [[72, 12, 6]] Bivariate Bicycle (BB72) syndrome-extraction circuit.
Zero `sorry`, zero `native_decide`, zero external signature axioms.
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore

namespace BB72CircuitDistance.{ns_name}

/-! ### Torus Shift Maps (O(1) Bitwise Linear Operators) -/

@[inline] def shiftCheckX (s : Nat) : Nat :=
  ((s &&& 0x3fffffff) <<< 6) ^^^ ((s >>> 30) &&& 63)

@[inline] def shiftCheckY (s : Nat) : Nat :=
  ((s &&& 0x7df7df7df) <<< 1) ^^^ ((s &&& 0x820820820) >>> 5)

@[inline] def shiftTempX (t : Nat) : Nat :=
  ((t &&& {hex(MASK252_X_LO)}) <<< 6) ^^^ ((t &&& {hex(MASK252_X_HI)}) >>> 30)

@[inline] def shiftTempY (t : Nat) : Nat :=
  ((t &&& {hex(MASK252_Y_LO)}) <<< 1) ^^^ ((t &&& {hex(MASK252_Y_HI)}) >>> 5)

private theorem mask_shift_xor (m1 m2 k1 k2 a b : Nat) :
    ((((a ^^^ b) &&& m1) <<< k1) ^^^ (((a ^^^ b) &&& m2) >>> k2)) =
    (((a &&& m1) <<< k1) ^^^ ((a &&& m2) >>> k2)) ^^^
    (((b &&& m1) <<< k1) ^^^ ((b &&& m2) >>> k2)) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (k1 ≤ i) <;> cases m1.testBit (i - k1) <;> cases m2.testBit (k2 + i) <;>
    cases a.testBit (i - k1) <;> cases b.testBit (i - k1) <;>
    cases a.testBit (k2 + i) <;> cases b.testBit (k2 + i) <;> rfl

theorem shiftCheckX_zero : shiftCheckX 0 = 0 := rfl
theorem shiftCheckY_zero : shiftCheckY 0 = 0 := rfl
theorem shiftTempX_zero : shiftTempX 0 = 0 := rfl
theorem shiftTempY_zero : shiftTempY 0 = 0 := rfl

theorem shiftCheckX_xor (a b : Nat) : shiftCheckX (a ^^^ b) = shiftCheckX a ^^^ shiftCheckX b := by
  unfold shiftCheckX
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (6 ≤ i) <;> cases (0x3fffffff : Nat).testBit (i - 6) <;> cases (63 : Nat).testBit i <;>
    cases a.testBit (i - 6) <;> cases b.testBit (i - 6) <;>
    cases a.testBit (30 + i) <;> cases b.testBit (30 + i) <;> rfl

theorem shiftCheckY_xor (a b : Nat) : shiftCheckY (a ^^^ b) = shiftCheckY a ^^^ shiftCheckY b :=
  mask_shift_xor 0x7df7df7df 0x820820820 1 5 a b

theorem shiftTempX_xor (a b : Nat) : shiftTempX (a ^^^ b) = shiftTempX a ^^^ shiftTempX b :=
  mask_shift_xor {hex(MASK252_X_LO)} {hex(MASK252_X_HI)} 6 30 a b

theorem shiftTempY_xor (a b : Nat) : shiftTempY (a ^^^ b) = shiftTempY a ^^^ shiftTempY b :=
  mask_shift_xor {hex(MASK252_Y_LO)} {hex(MASK252_Y_HI)} 1 5 a b

/-! ### Linear Observable Translation Maps `(M, M⁻¹, N)` -/

private theorem nat_split_hi (n o : Nat) (ho : o < 2 ^ (n + 1)) :
    o = (o % 2 ^ n) ^^^ (if o.testBit n then 1 <<< n else 0) ∧ o % 2 ^ n < 2 ^ n := by
  refine ⟨?_, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · have hne : i ≠ n := by omega
    have hb : (if o.testBit n then 1 <<< n else 0).testBit i = false := by
      cases o.testBit n
      · exact Nat.zero_testBit i
      · simp [Nat.testBit_shiftLeft]; omega
    simp [hi, hb]
  · by_cases heq : i = n
    · subst heq
      have hlt : ¬(i < i) := Nat.lt_irrefl i
      simp only [hlt, decide_false, Bool.false_and, Bool.false_xor]
      cases hbit : o.testBit i
      · simp [Nat.zero_testBit]
      · simp [Nat.testBit_shiftLeft]
    · have hgt : n + 1 ≤ i := by omega
      have hoi : o.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) hgt))
      have hb : (if o.testBit n then 1 <<< n else 0).testBit i = false := by
        cases o.testBit n
        · exact Nat.zero_testBit i
        · simp [Nat.testBit_shiftLeft]
          intro hle
          have h1 : i - n ≠ 0 := by omega
          exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : i - n ≠ 0))
      simp [hi, hoi, hb]

private theorem mat_xor_helper (f finv : Nat → Nat)
    (hf0 : f 0 = 0) (hfxor : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hinv0 : finv 0 = 0) (hinvxor : ∀ a b, finv (a ^^^ b) = finv a ^^^ finv b)
    (hbasis : allRange 12 (fun k => finv (f (1 <<< k)) == (1 <<< k)) = true)
    (o : Nat) (ho : o < 4096) : f o = 0 ↔ o = 0 := by
  have hid : ∀ n, n ≤ 12 → ∀ x, x < 2 ^ n → finv (f x) = x := by
    intro n
    induction n with
    | zero =>
      intro _ x hx
      have hx0 : x = 0 := by omega
      subst hx0
      rw [hf0, hinv0]
    | succ n ih =>
      intro hn x hx
      obtain ⟨hsplit, hlt⟩ := nat_split_hi n x hx
      have heq1 : finv (f x) = finv (f ((x % 2 ^ n) ^^^ (if x.testBit n then 1 <<< n else 0))) :=
        congrArg (fun t => finv (f t)) hsplit
      rw [heq1, hfxor, hinvxor, ih (by omega) _ hlt]
      have hterm : finv (f (if x.testBit n then 1 <<< n else 0)) = (if x.testBit n then 1 <<< n else 0) := by
        cases x.testBit n
        · simp [hf0, hinv0]
        · exact beq_iff_eq.mp (allRange_sound 12 _ hbasis n (by omega))
      rw [hterm, ← hsplit]
  constructor
  · intro hfo
    have := hid 12 (by omega) o ho
    rw [hfo, hinv0] at this
    exact this.symm
  · intro h; subst h; exact hf0

private theorem lin12_xor (cols : List Nat) (a b : Nat) :
    let apply (v : Nat) := (List.range cols.length).foldl (fun acc i =>
      if v.testBit i then acc ^^^ cols.getD i 0 else acc) 0
    apply (a ^^^ b) = apply a ^^^ apply b := by
  intro apply
  have hfold : ∀ k x1 x2,
      (List.range k).foldl (fun acc i => if (a ^^^ b).testBit i then acc ^^^ cols.getD i 0 else acc) (x1 ^^^ x2) =
      (List.range k).foldl (fun acc i => if a.testBit i then acc ^^^ cols.getD i 0 else acc) x1 ^^^
      (List.range k).foldl (fun acc i => if b.testBit i then acc ^^^ cols.getD i 0 else acc) x2 := by
    intro k
    induction k with
    | zero => intro x1 x2; rfl
    | succ k ih =>
      intro x1 x2
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih x1 x2, Nat.testBit_xor]
      cases a.testBit k <;> cases b.testBit k <;>
        simp [Nat.xor_assoc, Nat.xor_comm, nat_xor_left_comm, nat_xor_cancel_left]
  simpa [apply] using hfold cols.length 0 0

private def applyCols (cols : List Nat) (v : Nat) : Nat :=
  (List.range cols.length).foldl (fun acc i =>
    if v.testBit i then acc ^^^ cols.getD i 0 else acc) 0

private theorem applyCols_zero (cols : List Nat) : applyCols cols 0 = 0 := by
  unfold applyCols
  have h : ∀ k, (List.range k).foldl (fun acc i => if (0 : Nat).testBit i then acc ^^^ cols.getD i 0 else acc) 0 = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp [Nat.zero_testBit]
  exact h cols.length

private theorem applyCols_xor (cols : List Nat) (a b : Nat) :
    applyCols cols (a ^^^ b) = applyCols cols a ^^^ applyCols cols b :=
  lin12_xor cols a b

def mxCols : List Nat := [{", ".join(hex(c) for c in Mx)}]
def mxInvCols : List Nat := [{", ".join(hex(c) for c in MxInv)}]
def nxCols : List Nat := [{", ".join(hex(c) for c in Nx)}]
def myCols : List Nat := [{", ".join(hex(c) for c in My)}]
def myInvCols : List Nat := [{", ".join(hex(c) for c in MyInv)}]
def nyCols : List Nat := [{", ".join(hex(c) for c in Ny)}]

private theorem mx_inv_ok : allRange 12 (fun k => applyCols mxInvCols (applyCols mxCols (1 <<< k)) == (1 <<< k)) = true := by
  decide +kernel

private theorem my_inv_ok : allRange 12 (fun k => applyCols myInvCols (applyCols myCols (1 <<< k)) == (1 <<< k)) = true := by
  decide +kernel

/-! ### Untrusted Certificate Tables (`keys`, `buckets`, `keyTrie`, `pairTrie`, `sepTrie`) -/

def keys : Vec180 Nat :=
{fmt_vec180([hex(k) for k in ordered_keys], "0")}

def buckets : Vec180 (List Nat) :=
{fmt_vec180(["[" + ", ".join(hex(t) for t in b) + "]" for b in ordered_buckets], "[]")}

private def empty16KT : Vec16 (List (Nat × Nat)) := Vec16.replicate []
private def empty256KT : Vec16 (Vec16 (List (Nat × Nat))) := Vec16.replicate empty16KT

{fmt_trie12_split(kt_buckets, "keyTrie", "(Nat × Nat)", "empty16KT", "empty256KT")}

private def empty16PT : Vec16 (List PairEntry) := Vec16.replicate []
private def empty256PT : Vec16 (Vec16 (List PairEntry)) := Vec16.replicate empty16PT

{fmt_trie12_split(pt_buckets, "pairTrie", "PairEntry", "empty16PT", "empty256PT")}

private def empty16ST : Vec16 (List SepEntry) := Vec16.replicate []
private def empty256ST : Vec16 (Vec16 (List SepEntry)) := Vec16.replicate empty16ST

{fmt_trie12_split(st_buckets, "sepTrie", "SepEntry", "empty16ST", "empty256ST")}

/-! ### Kernel-Checked Gate Obligations (ZERO `sorry`, ZERO `native_decide`) -/

/-- Well-formedness of IBM's pinned 6-round BB72 circuit (`ibmBB72Circuit`). -/
private def checkOpWf (op : Op) : Bool :=
  match op with
  | .cnot ctrl tgt _ => decide (ctrl < 144 ∧ tgt < 144 ∧ ctrl ≠ tgt)
  | .prepX j _ => decide (j < 36)
  | .prepZ j _ => decide (j < 36)
  | .measX j bit _ => decide (j < 36 ∧ bit < 288)
  | .measZ j bit _ => decide (j < 36 ∧ bit < 288)
  | .idle q _ => decide (q < 144)

private theorem checkOpWf_sound (op : Op) (h : checkOpWf op = true) : op.wf := by
  cases op <;> simp only [checkOpWf, Op.wf, Op.wfR] at h ⊢ <;> exact of_decide_eq_true h

theorem ibmCircuit_wf : ∀ op ∈ ibmBB72Circuit ibmStandardSchedule, op.wf := by
  have hall : (ibmBB72Circuit ibmStandardSchedule).all checkOpWf = true := by decide +kernel
  intro op hop
  exact checkOpWf_sound op (List.all_eq_true.mp hall op hop)

/-- Gate 1 (Day 3-4): Single-pass backward catalogue binding directly on IBM's pinned circuit. -/
theorem catalogue_complete :
    bwdCheckCatalogue {sec_ctor} (ibmBB72Circuit ibmStandardSchedule) keys buckets keyTrie = true := by
  decide +kernel

/-- Gate 2 (Day 5a): Pair-trie verification ruling out ALL weight ≤ 4 silent logicals. -/
theorem pairTrie_complete : checkPairTrie keys pairTrie = true := by
  decide +kernel

/-- Gate 3 (Day 5b): Torus translation symmetry checks on the 180 keys & buckets. -/
private theorem symX_syn_ok :
    allRange 180 (fun i => synPart (keys.get (permTorusX i)) == shiftCheckX (synPart (keys.get i))) = true := by
  decide +kernel

private theorem symX_obs_ok :
    allRange 180 (fun i => obsPart (keys.get (permTorusX i)) ==
      (applyCols mxCols (obsPart (keys.get i)) ^^^ applyCols nxCols (synPart (keys.get i)))) = true := by
  decide +kernel

private theorem symX_bkt_ok :
    allRange 180 (fun i => listMapEq shiftTempX (buckets.get i) (buckets.get (permTorusX i))) = true := by
  decide +kernel

private theorem symY_syn_ok :
    allRange 180 (fun i => synPart (keys.get (permTorusY i)) == shiftCheckY (synPart (keys.get i))) = true := by
  decide +kernel

private theorem symY_obs_ok :
    allRange 180 (fun i => obsPart (keys.get (permTorusY i)) ==
      (applyCols myCols (obsPart (keys.get i)) ^^^ applyCols nyCols (synPart (keys.get i)))) = true := by
  decide +kernel

private theorem symY_bkt_ok :
    allRange 180 (fun i => listMapEq shiftTempY (buckets.get i) (buckets.get (permTorusY i))) = true := by
  decide +kernel

private theorem obs_lt_ok :
    allRange 180 (fun i => decide (obsPart (keys.get i) < 4096)) = true := by
  decide +kernel

def symX : BucketSym keys buckets where
  perm := permTorusX
  tSyn := shiftCheckX
  tObsM := applyCols mxCols
  tObsN := applyCols nxCols
  tTemp := shiftTempX
  perm_lt := fun i hi => by unfold permTorusX; omega
  perm_inj := fun i hi j hj heq => by unfold permTorusX at heq; omega
  tSyn_zero := shiftCheckX_zero
  tSyn_xor := shiftCheckX_xor
  tObsM_zero_iff := fun o ho =>
    mat_xor_helper (applyCols mxCols) (applyCols mxInvCols)
      (applyCols_zero mxCols) (applyCols_xor mxCols)
      (applyCols_zero mxInvCols) (applyCols_xor mxInvCols) mx_inv_ok o ho
  tObsM_xor := applyCols_xor mxCols
  tObsN_zero := applyCols_zero nxCols
  tObsN_xor := applyCols_xor nxCols
  tTemp_zero := shiftTempX_zero
  tTemp_xor := shiftTempX_xor
  syn_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symX_syn_ok i hi)
  obs_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symX_obs_ok i hi)
  obs_lt := fun i hi => of_decide_eq_true (allRange_sound 180 _ obs_lt_ok i hi)
  bucket_compat := fun i hi t ht =>
    listMapEq_mem shiftTempX _ _ (allRange_sound 180 _ symX_bkt_ok i hi) t ht

def symY : BucketSym keys buckets where
  perm := permTorusY
  tSyn := shiftCheckY
  tObsM := applyCols myCols
  tObsN := applyCols nyCols
  tTemp := shiftTempY
  perm_lt := fun i hi => by unfold permTorusY; omega
  perm_inj := fun i hi j hj heq => by unfold permTorusY at heq; omega
  tSyn_zero := shiftCheckY_zero
  tSyn_xor := shiftCheckY_xor
  tObsM_zero_iff := fun o ho =>
    mat_xor_helper (applyCols myCols) (applyCols myInvCols)
      (applyCols_zero myCols) (applyCols_xor myCols)
      (applyCols_zero myInvCols) (applyCols_xor myInvCols) my_inv_ok o ho
  tObsM_xor := applyCols_xor myCols
  tObsN_zero := applyCols_zero nyCols
  tObsN_xor := applyCols_xor nyCols
  tTemp_zero := shiftTempY_zero
  tTemp_xor := shiftTempY_xor
  syn_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symY_syn_ok i hi)
  obs_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symY_obs_ok i hi)
  obs_lt := fun i hi => of_decide_eq_true (allRange_sound 180 _ obs_lt_ok i hi)
  bucket_compat := fun i hi t ht =>
    listMapEq_mem shiftTempY _ _ (allRange_sound 180 _ symY_bkt_ok i hi) t ht

/-- Gate 4 (Day 5c — THE SCALE GATE):
    Exhaustive kernel-checked scan of all 34,835 orbit-representative triples
    across all 5 torus orbits, discharging every hitting 5-tuple via `guards256`. -/
theorem orbit0_complete : checkOrbitRep keys buckets pairTrie sepTrie 0 = true := by
  decide +kernel

theorem orbit1_complete : checkOrbitRep keys buckets pairTrie sepTrie 36 = true := by
  decide +kernel

theorem orbit2_complete : checkOrbitRep keys buckets pairTrie sepTrie 72 = true := by
  decide +kernel

theorem orbit3_complete : checkOrbitRep keys buckets pairTrie sepTrie 108 = true := by
  decide +kernel

theorem orbit4_complete : checkOrbitRep keys buckets pairTrie sepTrie 144 = true := by
  decide +kernel

/-- **MAIN FULL-SECTOR COMPLETENESS THEOREM ({sector}-error sector):**
    For EVERY physical fault history `hist : List PhysFault` of weight `≤ 5`
    on IBM's pinned 6-round BB72 circuit (`sbravyi/BivariateBicycleCodes@fa77e33`),
    if all 288 sparsified detectors vanish, then all 12 `{obs_fn}` observables vanish! -/
theorem bb72_{sector}_sector_distance_ge_6 (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72Circuit ibmStandardSchedule
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops hist) 0 0
    sparsifyDet res.2 = 0 → {obs_fn} res.1 = 0 :=
  sector_distance_ge_6 {sec_ctor} (ibmBB72Circuit ibmStandardSchedule) ibmCircuit_wf
    keys buckets keyTrie pairTrie sepTrie
    catalogue_complete pairTrie_complete
    symX rfl symY rfl
    orbit0_complete orbit1_complete orbit2_complete orbit3_complete orbit4_complete
    hist hw

end BB72CircuitDistance.{ns_name}
'''

    out_path = ROOT / "BB72CircuitDistance" / f"{mod_name}.lean"
    out_path.write_text(lean_src)
    print(f"Wrote {out_path} ({len(lean_src):,} bytes)")


def main():
    for sec in ("X", "Z"):
        generate_sector(sec)


if __name__ == "__main__":
    main()
