"""Generate Phase 2 kernel-checked Lean 4 certificates & schedule-auditor suite:
  1. BB72CircuitDistance/CertR3.lean       (IBM fa77e33 standard schedule at R = 3, X & Z sectors, d = 6)
  2. BB72CircuitDistance/CertR12.lean      (IBM fa77e33 standard schedule at R = 12, X & Z sectors, d = 6)
  3. BB72CircuitDistance/AltD6Cert.lean    (altGoodD6Schedule at R = 6, X & Z sectors, exact d = 6)
  4. BB72CircuitDistance/ScheduleSuite.lean (hookD5 d=5, hookD4 d=4, comparisonD3 d=3, X & Z sectors)
Zero sorry, zero native_decide, zero external axioms.
"""
from __future__ import annotations

import json
import sys
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import day1_day2_audit as A
import gen_sector_cert as GSC

ALT_GOOD_D6_SCHED = ([None, 0, 3, 4, 5, 1, 2], [4, 5, 0, 1, 2, 3, None])
HOOK_D5_SCHED = ([None, 0, 3, 1, 5, 2, 4], [1, 5, 2, 4, 0, 3, None])
HOOK_D4_SCHED = ([None, 0, 5, 1, 3, 2, 4], [1, 5, 0, 4, 2, 3, None])
COMP_D3_SCHED = ([None, 0, 3, 1, 4, 2, 5], [2, 5, 1, 4, 0, 3, None])


def mask_temp_x_y(n_temp_cycles: int) -> tuple[int, int, int, int]:
    """Compute bitmasks for torus X/Y shift across `n_temp_cycles` cycles (36 bits/cycle)."""
    x_lo = sum(((1 << 30) - 1) << (36 * c) for c in range(n_temp_cycles))
    x_hi = sum((63 << 30) << (36 * c) for c in range(n_temp_cycles))
    y_lo = sum(sum(0x1F << (6 * x) for x in range(6)) << (36 * c) for c in range(n_temp_cycles))
    y_hi = sum(sum(0x20 << (6 * x) for x in range(6)) << (36 * c) for c in range(n_temp_cycles))
    return x_lo, x_hi, y_lo, y_hi


def shift_temp_x_n(t: int, x_lo: int, x_hi: int) -> int:
    return ((t & x_lo) << 6) ^ ((t & x_hi) >> 30)


def shift_temp_y_n(t: int, y_lo: int, y_hi: int) -> int:
    return ((t & y_lo) << 1) ^ ((t & y_hi) >> 5)


def loc_to_lean_fault(loc: dict) -> str:
    kind = loc["kind"]
    pauli = loc["pauli"]
    if kind in ("CNOT_X", "CNOT_Z"):
        p1, p2 = pauli[0], pauli[1]
        return f"PhysFault.pair Pauli.{p1} Pauli.{p2}"
    else:
        return f"PhysFault.single Pauli.{pauli}"


def collect_groups(sector: str, R: int, sched, lx, lz):
    """Run forward_ibm_exact and return (locs, packed, ibm_cols, groups_temp, temp_to_loc)."""
    locs, packed, ibm_cols = A.forward_ibm_exact(sector, R, sched, lx, lz)
    n_temp_bits = 36 * (R + 1)
    groups: dict[int, set[int]] = {}
    temp_to_loc: dict[tuple[int, int], dict] = {}
    for loc, p, (_, obs) in zip(locs, packed, ibm_cols):
        if p == 0:
            continue
        final_syn = (p >> 72) & ((1 << 36) - 1)
        obs12 = sum(1 << o for o in obs)
        c48 = (obs12 << 36) | final_syn
        temp = p >> 108
        assert temp < (1 << n_temp_bits), f"temp overflow: {temp.bit_length()} vs {n_temp_bits}"
        if c48 != 0:
            groups.setdefault(c48, set()).add(temp)
            temp_to_loc.setdefault((c48, temp), loc)
    return locs, packed, ibm_cols, groups, temp_to_loc


def build_ordered_orbits(sector: str, R: int, groups: dict[int, set[int]], lx, lz, ref_keys: list[int] | None = None):
    """Order the 180 keys into 5 torus orbits of 36 and align bucket elements with torus shifts."""
    is_x = sector == "X"
    H_stab, L_stab, H_opp, L_opp = (
        (A.HX_MASKS, lx, A.HZ_MASKS, lz) if is_x else (A.HZ_MASKS, lz, A.HX_MASKS, lx)
    )
    Mx, MxInv, Nx = GSC.compute_mn(H_stab, L_stab, H_opp, L_opp, 1, 0)
    My, MyInv, Ny = GSC.compute_mn(H_stab, L_stab, H_opp, L_opp, 0, 1)
    x_lo, x_hi, y_lo, y_hi = mask_temp_x_y(R + 1)

    def shift_coarse_x(c48: int) -> int:
        s = c48 & ((1 << 36) - 1)
        o = c48 >> 36
        return ((GSC.apply_mat_cols(Mx, o) ^ GSC.apply_mat_cols(Nx, s)) << 36) | GSC.shift_check_x(s)

    def shift_coarse_y(c48: int) -> int:
        s = c48 & ((1 << 36) - 1)
        o = c48 >> 36
        return ((GSC.apply_mat_cols(My, o) ^ GSC.apply_mat_cols(Ny, s)) << 36) | GSC.shift_check_y(s)

    assert len(groups) == 180, f"Expected 180 coarse keys, got {len(groups)}"

    if ref_keys is not None:
        assert set(ref_keys) == set(groups.keys()), "Coarse key set mismatch vs reference!"
        ordered_keys = list(ref_keys)
        ordered_buckets: list[list[int]] = [[] for _ in range(180)]
        for orb_idx in range(5):
            base = 36 * orb_idx
            rep_k = ordered_keys[base]
            rep_bkt = sorted(groups[rep_k])
            cur_bx = rep_bkt
            for x in range(6):
                cur_by = cur_bx
                for y in range(6):
                    idx = base + 6 * x + y
                    assert set(cur_by) == groups[ordered_keys[idx]], f"Bucket orbit mismatch at {idx}"
                    ordered_buckets[idx] = cur_by
                    cur_by = [shift_temp_y_n(t, y_lo, y_hi) for t in cur_by]
                cur_bx = [shift_temp_x_n(t, x_lo, x_hi) for t in cur_bx]
    else:
        unseen = set(groups.keys())
        ordered_keys = []
        ordered_buckets = []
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
                    assert cur_y in unseen
                    assert set(cur_by) == groups[cur_y]
                    orb.append(cur_y)
                    orb_bkts.append(cur_by)
                    unseen.remove(cur_y)
                    cur_y = shift_coarse_y(cur_y)
                    cur_by = [shift_temp_y_n(t, y_lo, y_hi) for t in cur_by]
                cur_x = shift_coarse_x(cur_x)
                cur_bx = [shift_temp_x_n(t, x_lo, x_hi) for t in cur_bx]
            ordered_keys.extend(orb)
            ordered_buckets.extend(orb_bkts)

    for i in range(180):
        ix = 36 * (i // 36) + 6 * (((i % 36) // 6 + 1) % 6) + ((i % 36) % 6)
        iy = 36 * (i // 36) + 6 * ((i % 36) // 6) + (((i % 36) % 6 + 1) % 6)
        assert ordered_keys[ix] == shift_coarse_x(ordered_keys[i])
        assert ordered_keys[iy] == shift_coarse_y(ordered_keys[i])
        assert [shift_temp_x_n(t, x_lo, x_hi) for t in ordered_buckets[i]] == ordered_buckets[ix]
        assert [shift_temp_y_n(t, y_lo, y_hi) for t in ordered_buckets[i]] == ordered_buckets[iy]

    return ordered_keys, ordered_buckets, (Mx, MxInv, Nx, My, MyInv, Ny), (x_lo, x_hi, y_lo, y_hi)


def build_syn_map_and_separators(ordered_keys: list[int], ordered_buckets: list[list[int]]):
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
    return syn_map, sep_entries


def find_witness(sector: str, R: int, sched, target_w: int, lx, lz) -> list[tuple[int, str]]:
    """Find an exact physical witness of weight `target_w` with silent detectors and obs != 0."""
    locs, packed, ibm_cols, groups, temp_to_loc = collect_groups(sector, R, sched, lx, lz)
    # Build mapping from (det_mask_full, obs12) -> loc (prefer earliest cycle)
    sig_to_loc: dict[tuple[int, int], dict] = {}
    for loc, p, (_, obs) in zip(locs, packed, ibm_cols):
        if p == 0:
            continue
        raw_meas = p >> 72  # final_syn (36 bits) | temp (36*(R+1) bits)
        obs12 = sum(1 << o for o in obs)
        key = (raw_meas, obs12)
        if key not in sig_to_loc:
            sig_to_loc[key] = loc

    if target_w == 6:
        # Weight-6 logical in slot 7 IDLE of last noisy cycle (cyc = R - 1)
        data_qs = [0, 3, 6, 12, 27, 30] if sector == "X" else [0, 1, 2, 3, 20, 22]
        w_locs = [
            loc for loc in locs
            if loc["cycle"] == R - 1 and loc["slot"] == 7 and loc["kind"] == "IDLE"
            and int(loc["wires"][0].split(":")[1]) in data_qs
        ]
        assert len(w_locs) == 6
        return sorted((loc["loc_id"], loc_to_lean_fault(loc)) for loc in w_locs)

    # Restrict to cycle 0 and 1 faults for fast exact witness search at w in {3, 4, 5}
    early = [
        (p >> 72, sum(1 << o for o in obs), loc)
        for loc, p, (_, obs) in zip(locs, packed, ibm_cols)
        if p != 0 and loc["cycle"] <= 1
    ]
    # Deduplicate by (raw_meas, obs12) keeping lowest loc_id
    dedup_map: dict[tuple[int, int], dict] = {}
    for rm, ob, loc in early:
        if (rm, ob) not in dedup_map:
            dedup_map[(rm, ob)] = loc
    items = [(rm, ob, loc) for (rm, ob), loc in dedup_map.items()]
    M = len(items)
    idx_by_rm: dict[int, list[int]] = defaultdict(list)
    for i, (rm, ob, _) in enumerate(items):
        idx_by_rm[rm].append(i)

    if target_w == 3:
        for i in range(M):
            rm_i, ob_i, _ = items[i]
            for j in range(i + 1, M):
                rm_ij = rm_i ^ items[j][0]
                ob_ij = ob_i ^ items[j][1]
                for k in idx_by_rm.get(rm_ij, ()):
                    if k > j and (ob_ij ^ items[k][1]) != 0:
                        chosen = [items[i][2], items[j][2], items[k][2]]
                        if len({l["loc_id"] for l in chosen}) == 3:
                            return sorted((l["loc_id"], loc_to_lean_fault(l)) for l in chosen)

    if target_w == 4:
        # Pair table on cycle 0 only first
        c0 = [it for it in items if it[2]["cycle"] == 0]
        for pool in (c0, items):
            pair_map: dict[int, tuple[int, int, int]] = {}
            N = len(pool)
            for i in range(N):
                rm_i, ob_i, _ = pool[i]
                for j in range(i + 1, N):
                    rm_ij = rm_i ^ pool[j][0]
                    ob_ij = ob_i ^ pool[j][1]
                    prev = pair_map.get(rm_ij)
                    if prev is None:
                        pair_map[rm_ij] = (i, j, ob_ij)
                    elif prev[2] != ob_ij:
                        chosen = [pool[prev[0]][2], pool[prev[1]][2], pool[i][2], pool[j][2]]
                        if len({l["loc_id"] for l in chosen}) == 4:
                            return sorted((l["loc_id"], loc_to_lean_fault(l)) for l in chosen)

    if target_w == 5:
        # Use coarse keys + pair_map on exact raw_meas in cycle 0..1!
        ordered_keys, ordered_buckets, _, _ = build_ordered_orbits(sector, R, groups, lx, lz)
        syn_map: dict[int, tuple[int, list[tuple[int, int]]]] = {0: (0, [])}
        for i, k in enumerate(ordered_keys):
            s, o = k & ((1 << 36) - 1), k >> 36
            syn_map.setdefault(s, (o, []))
        for i in range(180):
            si, oi = ordered_keys[i] & ((1 << 36) - 1), ordered_keys[i] >> 36
            for j in range(i + 1, 180):
                s = si ^ (ordered_keys[j] & ((1 << 36) - 1))
                o = oi ^ (ordered_keys[j] >> 36)
                if s in syn_map:
                    syn_map[s][1].append((i, j))
                else:
                    syn_map[s] = (o, [(i, j)])
        for r in (0, 36, 72, 108, 144):
            sr, or_ = ordered_keys[r] & ((1 << 36) - 1), ordered_keys[r] >> 36
            for b in range(r + 1, 180):
                sb, ob = sr ^ (ordered_keys[b] & ((1 << 36) - 1)), or_ ^ (ordered_keys[b] >> 36)
                for c in range(b + 1, 180):
                    s = sb ^ (ordered_keys[c] & ((1 << 36) - 1))
                    q = ob ^ (ordered_keys[c] >> 36)
                    hit = syn_map.get(s)
                    if hit is None or hit[0] == q:
                        continue
                    for d, e in hit[1]:
                        if c < d < e:
                            tup = (r, b, c, d, e)
                            bks = [ordered_buckets[idx] for idx in tup]
                            # Check if temp XOR = 0 has a solution across bks!
                            rows = []
                            base = 0
                            for g in bks:
                                rep_t = min(g)
                                base ^= rep_t
                                rows.extend(v ^ rep_t for v in g)
                            ep = A.echelon(rows)
                            if A.reduced(base, ep) == 0:
                                # Brute-force exact 5-element temp XOR = 0 in these 5 small buckets!
                                pair_de = {td ^ te: (td, te) for td in bks[3] for te in bks[4]}
                                for tr in bks[0]:
                                    for tb in bks[1]:
                                        for tc in bks[2]:
                                            need = tr ^ tb ^ tc
                                            if need in pair_de:
                                                td, te = pair_de[need]
                                                chosen = [
                                                    temp_to_loc[(ordered_keys[idx], t)]
                                                    for idx, t in zip(tup, (tr, tb, tc, td, te))
                                                ]
                                                if len({l["loc_id"] for l in chosen}) == 5:
                                                    return sorted((l["loc_id"], loc_to_lean_fault(l)) for l in chosen)

    raise RuntimeError(f"Could not find weight-{target_w} witness for sector={sector} R={R}")


def fmt_witness_def(name: str, entries: list[tuple[int, str]]) -> str:
    max_id = max(idx for idx, _ in entries) + 1
    body = ",\n".join(f"    ({idx}, {pf})" for idx, pf in entries)
    return f"def {name} : List PhysFault :=\n  sparseFaults {max_id} [\n{body}\n  ]"


def fmt_vec180_split(items: list[str], default: str, prefix: str, elem_ty: str) -> str:
    """Emit a 180-entry Vec180 split into 12 small `Vec16` definitions so large
    468-bit temporal buckets elaborate in O(N) time under default maxHeartbeats."""
    padded = list(items) + [default] * (192 - len(items))
    defs = []
    refs = []
    for b in range(12):
        chunk = padded[16 * b : 16 * (b + 1)]
        bname = f"{prefix}_b{b}"
        defs.append(f"private def {bname} : Vec16 ({elem_ty}) := " + GSC.fmt_vec16(chunk))
        refs.append(bname)
    defs.append(f"def {prefix} : Vec180 ({elem_ty}) := ⟨" + ", ".join(refs) + "⟩")
    return "\n".join(defs)


def gen_multi_round_module(R: int, lx, lz, ref_keys_X: list[int], ref_keys_Z: list[int]) -> dict:
    """Generate BB72CircuitDistance/CertR{R}.lean reusing SectorX/SectorZ keys & pairTrie."""
    t0 = time.perf_counter()
    n_det = 36 * (R + 2)
    n_temp = 36 * (R + 1)
    use_512 = n_temp > 256
    guard_fn = "guards512" if use_512 else "guards256"
    guard_thm = "guards512_excludes_five" if use_512 else "guards256_excludes_five"
    orbit_fn = "checkOrbitRep512" if use_512 else "checkOrbitRep"
    x_lo, x_hi, y_lo, y_hi = mask_temp_x_y(R + 1)

    sec_blocks = []
    sec_stats = {}
    for sector, ref_keys in (("X", ref_keys_X), ("Z", ref_keys_Z)):
        ts = time.perf_counter()
        _, _, _, groups, _ = collect_groups(sector, R, A.STANDARD_SCHED, lx, lz)
        ordered_keys, ordered_buckets, _, _ = build_ordered_orbits(sector, R, groups, lx, lz, ref_keys=ref_keys)
        _, sep_entries = build_syn_map_and_separators(ordered_keys, ordered_buckets)
        witness = find_witness(sector, R, A.STANDARD_SCHED, 6, lx, lz)

        st_buckets: list[list[str]] = [[] for _ in range(4096)]
        for (r, b, c, d, e), dual in sorted(sep_entries.items()):
            st_buckets[GSC.hash_tuple5(r, b, c, d, e)].append(
                f"(({r}, {b}, {c}, {d}, {e}), {hex(dual)})"
            )

        sec_ctor = "Sector.X" if sector == "X" else "Sector.Z"
        obs_fn = "lzLogical" if sector == "X" else "lxLogical"
        ns_ref = f"Sector{sector}"
        ns_sub = f"CertR{R}.{sector}"

        block = f'''namespace {ns_sub}

{fmt_vec180_split(["[" + ", ".join(hex(t) for t in b) + "]" for b in ordered_buckets], "[]", "buckets", "List Nat")}

private def empty16ST : Vec16 (List SepEntry) := Vec16.replicate []
private def empty256ST : Vec16 (Vec16 (List SepEntry)) := Vec16.replicate empty16ST

{GSC.fmt_trie12_split(st_buckets, "sepTrie", "SepEntry", "empty16ST", "empty256ST")}

theorem catalogue_complete :
    bwdCheckCatalogueR {n_temp} {sec_ctor} (ibmBB72CircuitR {R} ibmStandardSchedule)
      {ns_ref}.keys buckets {ns_ref}.keyTrie = true := by
  decide +kernel

private theorem symX_bkt_ok :
    allRange 180 (fun i => listMapEq shiftTempXR{R} (buckets.get i) (buckets.get (permTorusX i))) = true := by
  decide +kernel

private theorem symY_bkt_ok :
    allRange 180 (fun i => listMapEq shiftTempYR{R} (buckets.get i) (buckets.get (permTorusY i))) = true := by
  decide +kernel

def symX : BucketSym {ns_ref}.keys buckets where
  perm := permTorusX
  tSyn := {ns_ref}.symX.tSyn
  tObsM := {ns_ref}.symX.tObsM
  tObsN := {ns_ref}.symX.tObsN
  tTemp := shiftTempXR{R}
  perm_lt := {ns_ref}.symX.perm_lt
  perm_inj := {ns_ref}.symX.perm_inj
  tSyn_zero := {ns_ref}.symX.tSyn_zero
  tSyn_xor := {ns_ref}.symX.tSyn_xor
  tObsM_zero_iff := {ns_ref}.symX.tObsM_zero_iff
  tObsM_xor := {ns_ref}.symX.tObsM_xor
  tObsN_zero := {ns_ref}.symX.tObsN_zero
  tObsN_xor := {ns_ref}.symX.tObsN_xor
  tTemp_zero := shiftTempXR{R}_zero
  tTemp_xor := shiftTempXR{R}_xor
  syn_compat := {ns_ref}.symX.syn_compat
  obs_compat := {ns_ref}.symX.obs_compat
  obs_lt := {ns_ref}.symX.obs_lt
  bucket_compat := fun i hi t ht =>
    listMapEq_mem shiftTempXR{R} _ _ (allRange_sound 180 _ symX_bkt_ok i hi) t ht

def symY : BucketSym {ns_ref}.keys buckets where
  perm := permTorusY
  tSyn := {ns_ref}.symY.tSyn
  tObsM := {ns_ref}.symY.tObsM
  tObsN := {ns_ref}.symY.tObsN
  tTemp := shiftTempYR{R}
  perm_lt := {ns_ref}.symY.perm_lt
  perm_inj := {ns_ref}.symY.perm_inj
  tSyn_zero := {ns_ref}.symY.tSyn_zero
  tSyn_xor := {ns_ref}.symY.tSyn_xor
  tObsM_zero_iff := {ns_ref}.symY.tObsM_zero_iff
  tObsM_xor := {ns_ref}.symY.tObsM_xor
  tObsN_zero := {ns_ref}.symY.tObsN_zero
  tObsN_xor := {ns_ref}.symY.tObsN_xor
  tTemp_zero := shiftTempYR{R}_zero
  tTemp_xor := shiftTempYR{R}_xor
  syn_compat := {ns_ref}.symY.syn_compat
  obs_compat := {ns_ref}.symY.obs_compat
  obs_lt := {ns_ref}.symY.obs_lt
  bucket_compat := fun i hi t ht =>
    listMapEq_mem shiftTempYR{R} _ _ (allRange_sound 180 _ symY_bkt_ok i hi) t ht

theorem orbit0_complete : {orbit_fn} {ns_ref}.keys buckets {ns_ref}.pairTrie sepTrie 0 = true := by
  decide +kernel

theorem orbit1_complete : {orbit_fn} {ns_ref}.keys buckets {ns_ref}.pairTrie sepTrie 36 = true := by
  decide +kernel

theorem orbit2_complete : {orbit_fn} {ns_ref}.keys buckets {ns_ref}.pairTrie sepTrie 72 = true := by
  decide +kernel

theorem orbit3_complete : {orbit_fn} {ns_ref}.keys buckets {ns_ref}.pairTrie sepTrie 108 = true := by
  decide +kernel

theorem orbit4_complete : {orbit_fn} {ns_ref}.keys buckets {ns_ref}.pairTrie sepTrie 144 = true := by
  decide +kernel

theorem bb72_{sector}_r{R}_distance_ge_6 (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72CircuitR {R} ibmStandardSchedule
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops hist) 0 0
    sparsifyDetR {n_det} res.2 = 0 → {obs_fn} res.1 = 0 :=
  sector_distance_ge_6_R {n_temp} {guard_fn} {guard_thm} {sec_ctor}
    (ibmBB72CircuitR {R} ibmStandardSchedule) ibmCircuitR{R}_wf
    {ns_ref}.keys buckets {ns_ref}.keyTrie {ns_ref}.pairTrie sepTrie
    catalogue_complete {ns_ref}.pairTrie_complete
    symX rfl symY rfl
    orbit0_complete orbit1_complete orbit2_complete orbit3_complete orbit4_complete
    hist hw

{fmt_witness_def(f"witness{sector}6", witness)}

theorem bb72_{sector}_r{R}_witness_weight_6 :
    let ops := ibmBB72CircuitR {R} ibmStandardSchedule
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops witness{sector}6) 0 0
    physWeight witness{sector}6 = 6 ∧ sparsifyDetR {n_det} res.2 = 0 ∧ {obs_fn} res.1 ≠ 0 := by
  have h1 : physWeightTR witness{sector}6 0 = 6 := by decide +kernel
  have h2 : let res := execFwdHist {sec_ctor} (ibmBB72CircuitR {R} ibmStandardSchedule) witness{sector}6 0 0
      sparsifyDetR {n_det} res.2 = 0 ∧ {obs_fn} res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

end {ns_sub}
'''
        sec_blocks.append(block)
        sec_stats[sector] = {
            "total_bucket_entries": sum(len(b) for b in ordered_buckets),
            "max_bucket_size": max(len(b) for b in ordered_buckets),
            "separators": len(sep_entries),
            "gen_sec": round(time.perf_counter() - ts, 3),
        }

    src = f'''/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Machine-checked Lean 4 exact circuit-distance `d_circ = 6` certificates for IBM's
pinned `fa77e33` BB72 circuit at `R = {R}` noisy rounds ({n_det} detectors, both X & Z sectors).
Reuses `SectorX`/`SectorZ` coarse keys, `keyTrie`, and `pairTrie` with zero duplication.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore
import BB72CircuitDistance.SectorXCert
import BB72CircuitDistance.SectorZCert

namespace BB72CircuitDistance

@[inline] def shiftTempXR{R} (t : Nat) : Nat :=
  ((t &&& {hex(x_lo)}) <<< 6) ^^^ ((t &&& {hex(x_hi)}) >>> 30)

@[inline] def shiftTempYR{R} (t : Nat) : Nat :=
  ((t &&& {hex(y_lo)}) <<< 1) ^^^ ((t &&& {hex(y_hi)}) >>> 5)

private theorem mask_shift_xor_r{R} (m1 m2 k1 k2 a b : Nat) :
    ((((a ^^^ b) &&& m1) <<< k1) ^^^ (((a ^^^ b) &&& m2) >>> k2)) =
    (((a &&& m1) <<< k1) ^^^ ((a &&& m2) >>> k2)) ^^^
    (((b &&& m1) <<< k1) ^^^ ((b &&& m2) >>> k2)) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  cases decide (k1 ≤ i) <;> cases m1.testBit (i - k1) <;> cases m2.testBit (k2 + i) <;>
    cases a.testBit (i - k1) <;> cases b.testBit (i - k1) <;>
    cases a.testBit (k2 + i) <;> cases b.testBit (k2 + i) <;> rfl

theorem shiftTempXR{R}_zero : shiftTempXR{R} 0 = 0 := rfl
theorem shiftTempYR{R}_zero : shiftTempYR{R} 0 = 0 := rfl

theorem shiftTempXR{R}_xor (a b : Nat) : shiftTempXR{R} (a ^^^ b) = shiftTempXR{R} a ^^^ shiftTempXR{R} b :=
  mask_shift_xor_r{R} {hex(x_lo)} {hex(x_hi)} 6 30 a b

theorem shiftTempYR{R}_xor (a b : Nat) : shiftTempYR{R} (a ^^^ b) = shiftTempYR{R} a ^^^ shiftTempYR{R} b :=
  mask_shift_xor_r{R} {hex(y_lo)} {hex(y_hi)} 1 5 a b

theorem ibmCircuitR{R}_wf : ∀ op ∈ ibmBB72CircuitR {R} ibmStandardSchedule, op.wfR {n_det} := by
  have hall : (ibmBB72CircuitR {R} ibmStandardSchedule).all (checkOpWfR {n_det}) = true := by decide +kernel
  intro op hop
  exact checkOpWfR_sound {n_det} op (List.all_eq_true.mp hall op hop)

/-- Tail-recursive sparse witness builder & weight/simulator helpers. -/
private def sparseFaultsAux (entries : List (Nat × PhysFault)) : Nat → List PhysFault → List PhysFault
  | 0, acc => acc
  | n + 1, acc =>
    let f := match entries.find? (fun p => p.1 == n) with
      | some (_, f) => f
      | none => PhysFault.none
    sparseFaultsAux entries n (f :: acc)

private def sparseFaults (len : Nat) (entries : List (Nat × PhysFault)) : List PhysFault :=
  sparseFaultsAux entries len []

private def physWeightTR : List PhysFault → Nat → Nat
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
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hf]; exact ih acc
    · simp only [↓reduceIte, List.filter_cons, hf, List.length_cons]
      rw [ih (acc + 1)]; unfold physWeight; omega

private def execFwdHist (sec : Sector) : List Op → List PhysFault → Nat → Nat → Nat × Nat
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

{chr(10).join(sec_blocks)}

end BB72CircuitDistance
'''
    out_path = ROOT / "BB72CircuitDistance" / f"CertR{R}.lean"
    out_path.write_text(src)
    nbytes = len(src.encode("utf-8"))
    tot = round(time.perf_counter() - t0, 3)
    print(f"Wrote {out_path} ({nbytes:,} bytes) in {tot}s: {sec_stats}")
    return {"bytes": nbytes, "gen_sec": tot, "sectors": sec_stats}


def gen_alt_d6_module(lx, lz) -> dict:
    """Generate BB72CircuitDistance/AltD6Cert.lean for altGoodD6Schedule (exact d=6, both sectors)."""
    t0 = time.perf_counter()
    sec_blocks = []
    sec_stats = {}
    for sector in ("X", "Z"):
        ts = time.perf_counter()
        _, _, _, groups, _ = collect_groups(sector, 6, ALT_GOOD_D6_SCHED, lx, lz)
        ordered_keys, ordered_buckets, _, _ = build_ordered_orbits(sector, 6, groups, lx, lz)
        syn_map, sep_entries = build_syn_map_and_separators(ordered_keys, ordered_buckets)
        witness = find_witness(sector, 6, ALT_GOOD_D6_SCHED, 6, lx, lz)

        kt_buckets: list[list[str]] = [[] for _ in range(4096)]
        for i, k in enumerate(ordered_keys):
            kt_buckets[GSC.hash12(k)].append(f"({hex(k)}, {i})")
        pt_buckets: list[list[str]] = [[] for _ in range(4096)]
        for s, (o, ps) in sorted(syn_map.items()):
            ps_str = "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"
            pt_buckets[GSC.hash12(s)].append(f"({hex(s)}, {hex(o)}, {ps_str})")
        st_buckets: list[list[str]] = [[] for _ in range(4096)]
        for (r, b, c, d, e), dual in sorted(sep_entries.items()):
            st_buckets[GSC.hash_tuple5(r, b, c, d, e)].append(
                f"(({r}, {b}, {c}, {d}, {e}), {hex(dual)})"
            )

        sec_ctor = "Sector.X" if sector == "X" else "Sector.Z"
        obs_fn = "lzLogical" if sector == "X" else "lxLogical"
        ns_ref = f"Sector{sector}"
        ns_sub = f"AltD6.{sector}"

        block = f'''namespace {ns_sub}

def keys : Vec180 Nat :=
{GSC.fmt_vec180([hex(k) for k in ordered_keys], "0")}

def buckets : Vec180 (List Nat) :=
{GSC.fmt_vec180(["[" + ", ".join(hex(t) for t in b) + "]" for b in ordered_buckets], "[]")}

private def empty16KT : Vec16 (List (Nat × Nat)) := Vec16.replicate []
private def empty256KT : Vec16 (Vec16 (List (Nat × Nat))) := Vec16.replicate empty16KT

{GSC.fmt_trie12_split(kt_buckets, "keyTrie", "(Nat × Nat)", "empty16KT", "empty256KT")}

private def empty16PT : Vec16 (List PairEntry) := Vec16.replicate []
private def empty256PT : Vec16 (Vec16 (List PairEntry)) := Vec16.replicate empty16PT

{GSC.fmt_trie12_split(pt_buckets, "pairTrie", "PairEntry", "empty16PT", "empty256PT")}

private def empty16ST : Vec16 (List SepEntry) := Vec16.replicate []
private def empty256ST : Vec16 (Vec16 (List SepEntry)) := Vec16.replicate empty16ST

{GSC.fmt_trie12_split(st_buckets, "sepTrie", "SepEntry", "empty16ST", "empty256ST")}

theorem catalogue_complete :
    bwdCheckCatalogue {sec_ctor} (ibmBB72Circuit altGoodD6Schedule) keys buckets keyTrie = true := by
  decide +kernel

theorem pairTrie_complete : checkPairTrie keys pairTrie = true := by
  decide +kernel

private theorem symX_syn_ok :
    allRange 180 (fun i => synPart (keys.get (permTorusX i)) == {ns_ref}.symX.tSyn (synPart (keys.get i))) = true := by
  decide +kernel

private theorem symX_obs_ok :
    allRange 180 (fun i => obsPart (keys.get (permTorusX i)) ==
      ({ns_ref}.symX.tObsM (obsPart (keys.get i)) ^^^ {ns_ref}.symX.tObsN (synPart (keys.get i)))) = true := by
  decide +kernel

private theorem symX_bkt_ok :
    allRange 180 (fun i => listMapEq {ns_ref}.shiftTempX (buckets.get i) (buckets.get (permTorusX i))) = true := by
  decide +kernel

private theorem symY_syn_ok :
    allRange 180 (fun i => synPart (keys.get (permTorusY i)) == {ns_ref}.symY.tSyn (synPart (keys.get i))) = true := by
  decide +kernel

private theorem symY_obs_ok :
    allRange 180 (fun i => obsPart (keys.get (permTorusY i)) ==
      ({ns_ref}.symY.tObsM (obsPart (keys.get i)) ^^^ {ns_ref}.symY.tObsN (synPart (keys.get i)))) = true := by
  decide +kernel

private theorem symY_bkt_ok :
    allRange 180 (fun i => listMapEq {ns_ref}.shiftTempY (buckets.get i) (buckets.get (permTorusY i))) = true := by
  decide +kernel

private theorem obs_lt_ok :
    allRange 180 (fun i => decide (obsPart (keys.get i) < 4096)) = true := by
  decide +kernel

def symX : BucketSym keys buckets where
  perm := permTorusX
  tSyn := {ns_ref}.symX.tSyn
  tObsM := {ns_ref}.symX.tObsM
  tObsN := {ns_ref}.symX.tObsN
  tTemp := {ns_ref}.shiftTempX
  perm_lt := {ns_ref}.symX.perm_lt
  perm_inj := {ns_ref}.symX.perm_inj
  tSyn_zero := {ns_ref}.symX.tSyn_zero
  tSyn_xor := {ns_ref}.symX.tSyn_xor
  tObsM_zero_iff := {ns_ref}.symX.tObsM_zero_iff
  tObsM_xor := {ns_ref}.symX.tObsM_xor
  tObsN_zero := {ns_ref}.symX.tObsN_zero
  tObsN_xor := {ns_ref}.symX.tObsN_xor
  tTemp_zero := {ns_ref}.shiftTempX_zero
  tTemp_xor := {ns_ref}.shiftTempX_xor
  syn_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symX_syn_ok i hi)
  obs_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symX_obs_ok i hi)
  obs_lt := fun i hi => of_decide_eq_true (allRange_sound 180 _ obs_lt_ok i hi)
  bucket_compat := fun i hi t ht =>
    listMapEq_mem {ns_ref}.shiftTempX _ _ (allRange_sound 180 _ symX_bkt_ok i hi) t ht

def symY : BucketSym keys buckets where
  perm := permTorusY
  tSyn := {ns_ref}.symY.tSyn
  tObsM := {ns_ref}.symY.tObsM
  tObsN := {ns_ref}.symY.tObsN
  tTemp := {ns_ref}.shiftTempY
  perm_lt := {ns_ref}.symY.perm_lt
  perm_inj := {ns_ref}.symY.perm_inj
  tSyn_zero := {ns_ref}.symY.tSyn_zero
  tSyn_xor := {ns_ref}.symY.tSyn_xor
  tObsM_zero_iff := {ns_ref}.symY.tObsM_zero_iff
  tObsM_xor := {ns_ref}.symY.tObsM_xor
  tObsN_zero := {ns_ref}.symY.tObsN_zero
  tObsN_xor := {ns_ref}.symY.tObsN_xor
  tTemp_zero := {ns_ref}.shiftTempY_zero
  tTemp_xor := {ns_ref}.shiftTempY_xor
  syn_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symY_syn_ok i hi)
  obs_compat := fun i hi => beq_iff_eq.mp (allRange_sound 180 _ symY_obs_ok i hi)
  obs_lt := fun i hi => of_decide_eq_true (allRange_sound 180 _ obs_lt_ok i hi)
  bucket_compat := fun i hi t ht =>
    listMapEq_mem {ns_ref}.shiftTempY _ _ (allRange_sound 180 _ symY_bkt_ok i hi) t ht

theorem orbit0_complete : checkOrbitRep keys buckets pairTrie sepTrie 0 = true := by decide +kernel
theorem orbit1_complete : checkOrbitRep keys buckets pairTrie sepTrie 36 = true := by decide +kernel
theorem orbit2_complete : checkOrbitRep keys buckets pairTrie sepTrie 72 = true := by decide +kernel
theorem orbit3_complete : checkOrbitRep keys buckets pairTrie sepTrie 108 = true := by decide +kernel
theorem orbit4_complete : checkOrbitRep keys buckets pairTrie sepTrie 144 = true := by decide +kernel

theorem altGoodD6_{sector}_distance_ge_6 (hist : List PhysFault) (hw : physWeight hist ≤ 5) :
    let ops := ibmBB72Circuit altGoodD6Schedule
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops hist) 0 0
    sparsifyDet res.2 = 0 → {obs_fn} res.1 = 0 :=
  sector_distance_ge_6 {sec_ctor} (ibmBB72Circuit altGoodD6Schedule) altGoodD6_wf
    keys buckets keyTrie pairTrie sepTrie
    catalogue_complete pairTrie_complete
    symX rfl symY rfl
    orbit0_complete orbit1_complete orbit2_complete orbit3_complete orbit4_complete
    hist hw

{fmt_witness_def(f"witness{sector}6", witness)}

theorem altGoodD6_{sector}_witness_weight_6 :
    let ops := ibmBB72Circuit altGoodD6Schedule
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops witness{sector}6) 0 0
    physWeight witness{sector}6 = 6 ∧ sparsifyDet res.2 = 0 ∧ {obs_fn} res.1 ≠ 0 := by
  have h1 : physWeightTR witness{sector}6 0 = 6 := by decide +kernel
  have h2 : let res := execFwdHist {sec_ctor} (ibmBB72Circuit altGoodD6Schedule) witness{sector}6 0 0
      sparsifyDet res.2 = 0 ∧ {obs_fn} res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

end {ns_sub}
'''
        sec_blocks.append(block)
        sec_stats[sector] = {
            "pair_syns": len(syn_map),
            "separators": len(sep_entries),
            "gen_sec": round(time.perf_counter() - ts, 3),
        }

    src = f'''/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Machine-checked Lean 4 exact circuit-distance `d_circ = 6` certificate for the
alternative valid depth-7 BB72 schedule `altGoodD6Schedule` (`R = 6`, X & Z sectors).
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore
import BB72CircuitDistance.SectorXCert
import BB72CircuitDistance.SectorZCert

namespace BB72CircuitDistance

theorem altGoodD6_wf : ∀ op ∈ ibmBB72Circuit altGoodD6Schedule, op.wf := by
  have hall : (ibmBB72Circuit altGoodD6Schedule).all (checkOpWfR 288) = true := by decide +kernel
  intro op hop
  exact checkOpWfR_sound 288 op (List.all_eq_true.mp hall op hop)

private def sparseFaultsAux (entries : List (Nat × PhysFault)) : Nat → List PhysFault → List PhysFault
  | 0, acc => acc
  | n + 1, acc =>
    let f := match entries.find? (fun p => p.1 == n) with
      | some (_, f) => f
      | none => PhysFault.none
    sparseFaultsAux entries n (f :: acc)

private def sparseFaults (len : Nat) (entries : List (Nat × PhysFault)) : List PhysFault :=
  sparseFaultsAux entries len []

private def physWeightTR : List PhysFault → Nat → Nat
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
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hf]; exact ih acc
    · simp only [↓reduceIte, List.filter_cons, hf, List.length_cons]
      rw [ih (acc + 1)]; unfold physWeight; omega

private def execFwdHist (sec : Sector) : List Op → List PhysFault → Nat → Nat → Nat × Nat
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

{chr(10).join(sec_blocks)}

end BB72CircuitDistance
'''
    out_path = ROOT / "BB72CircuitDistance" / "AltD6Cert.lean"
    out_path.write_text(src)
    nbytes = len(src.encode("utf-8"))
    tot = round(time.perf_counter() - t0, 3)
    print(f"Wrote {out_path} ({nbytes:,} bytes) in {tot}s: {sec_stats}")
    return {"bytes": nbytes, "gen_sec": tot, "sectors": sec_stats}


def gen_schedule_suite_module(lx, lz) -> dict:
    """Generate BB72CircuitDistance/ScheduleSuite.lean certifying exact d = 5, 4, 3 in BOTH sectors."""
    t0 = time.perf_counter()
    blocks = []
    stats = {}

    specs = [
        ("HookD5", "hookD5Schedule", HOOK_D5_SCHED, 5),
        ("HookD4", "hookD4Schedule", HOOK_D4_SCHED, 4),
        ("CompD3", "comparisonD3Schedule", COMP_D3_SCHED, 3),
    ]

    for ns_prefix, sched_lean, sched_py, target_d in specs:
        wf_name = f"{ns_prefix}_wf"
        blocks.append(f'''theorem {wf_name} : ∀ op ∈ ibmBB72Circuit {sched_lean}, op.wf := by
  have hall : (ibmBB72Circuit {sched_lean}).all (checkOpWfR 288) = true := by decide +kernel
  intro op hop
  exact checkOpWfR_sound 288 op (List.all_eq_true.mp hall op hop)
''')
        stats[ns_prefix] = {}
        for sector in ("X", "Z"):
            ts = time.perf_counter()
            _, _, _, groups, _ = collect_groups(sector, 6, sched_py, lx, lz)
            ordered_keys = sorted(groups.keys())
            assert len(ordered_keys) == 180
            ordered_buckets = [sorted(groups[k]) for k in ordered_keys]

            kt_buckets: list[list[str]] = [[] for _ in range(4096)]
            for i, k in enumerate(ordered_keys):
                kt_buckets[GSC.hash12(k)].append(f"({hex(k)}, {i})")

            witness = find_witness(sector, 6, sched_py, target_d, lx, lz)
            sec_ctor = "Sector.X" if sector == "X" else "Sector.Z"
            obs_fn = "lzLogical" if sector == "X" else "lxLogical"
            ns_sub = f"ScheduleSuite.{ns_prefix}_{sector}"

            extra_defs = ""
            lb_thm = ""
            if target_d == 5:
                syn_map: dict[int, tuple[int, list[tuple[int, int]]]] = {0: (0, [])}
                for i, k in enumerate(ordered_keys):
                    s, o = k & ((1 << 36) - 1), k >> 36
                    if s in syn_map:
                        assert syn_map[s][0] == o
                    else:
                        syn_map[s] = (o, [])
                for i in range(180):
                    si, oi = ordered_keys[i] & ((1 << 36) - 1), ordered_keys[i] >> 36
                    for j in range(i + 1, 180):
                        s = si ^ (ordered_keys[j] & ((1 << 36) - 1))
                        o = oi ^ (ordered_keys[j] >> 36)
                        if s in syn_map:
                            assert syn_map[s][0] == o
                            syn_map[s][1].append((i, j))
                        else:
                            syn_map[s] = (o, [(i, j)])
                pt_buckets: list[list[str]] = [[] for _ in range(4096)]
                for s, (o, ps) in sorted(syn_map.items()):
                    ps_str = "[" + ", ".join(f"({a}, {b})" for a, b in ps) + "]"
                    pt_buckets[GSC.hash12(s)].append(f"({hex(s)}, {hex(o)}, {ps_str})")
                extra_defs = f'''
private def empty16PT : Vec16 (List PairEntry) := Vec16.replicate []
private def empty256PT : Vec16 (Vec16 (List PairEntry)) := Vec16.replicate empty16PT

{GSC.fmt_trie12_split(pt_buckets, "pairTrie", "PairEntry", "empty16PT", "empty256PT")}

theorem pairTrie_complete : checkPairTrie keys pairTrie = true := by decide +kernel
'''
                lb_thm = f'''theorem distance_ge_5 (hist : List PhysFault) (hw : physWeight hist ≤ 4) :
    let ops := ibmBB72Circuit {sched_lean}
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops hist) 0 0
    sparsifyDet res.2 = 0 → {obs_fn} res.1 = 0 :=
  sector_distance_ge_5_R 252 {sec_ctor} (ibmBB72Circuit {sched_lean}) {wf_name}
    keys buckets keyTrie pairTrie catalogue_complete pairTrie_complete hist hw'''
            elif target_d == 4:
                st1_buckets: list[list[str]] = [[] for _ in range(4096)]
                seen_syn = {0: 0}
                st1_buckets[GSC.hash12(0)].append("(0x0, 0x0)")
                for k in ordered_keys:
                    s, o = k & ((1 << 36) - 1), k >> 36
                    if s in seen_syn:
                        assert seen_syn[s] == o
                    else:
                        seen_syn[s] = o
                        st1_buckets[GSC.hash12(s)].append(f"({hex(s)}, {hex(o)})")
                extra_defs = f'''
{GSC.fmt_trie12_split(st1_buckets, "synTrie", "(Nat × Nat)", "empty16KT", "empty256KT")}

theorem no_bad_le3 : checkNoBadLe3 keys synTrie = true := by decide +kernel
'''
                lb_thm = f'''theorem distance_ge_4 (hist : List PhysFault) (hw : physWeight hist ≤ 3) :
    let ops := ibmBB72Circuit {sched_lean}
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops hist) 0 0
    sparsifyDet res.2 = 0 → {obs_fn} res.1 = 0 :=
  sector_distance_ge_4_R 252 {sec_ctor} (ibmBB72Circuit {sched_lean}) {wf_name}
    keys buckets keyTrie synTrie catalogue_complete no_bad_le3 hist hw'''
            elif target_d == 3:
                extra_defs = '''
theorem no_bad_le2 : checkNoBadLe2 keys = true := by decide +kernel
'''
                lb_thm = f'''theorem distance_ge_3 (hist : List PhysFault) (hw : physWeight hist ≤ 2) :
    let ops := ibmBB72Circuit {sched_lean}
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops hist) 0 0
    sparsifyDet res.2 = 0 → {obs_fn} res.1 = 0 :=
  sector_distance_ge_3_R 252 {sec_ctor} (ibmBB72Circuit {sched_lean}) {wf_name}
    keys buckets keyTrie catalogue_complete no_bad_le2 hist hw'''

            block = f'''namespace {ns_sub}

def keys : Vec180 Nat :=
{GSC.fmt_vec180([hex(k) for k in ordered_keys], "0")}

def buckets : Vec180 (List Nat) :=
{GSC.fmt_vec180(["[" + ", ".join(hex(t) for t in b) + "]" for b in ordered_buckets], "[]")}

private def empty16KT : Vec16 (List (Nat × Nat)) := Vec16.replicate []
private def empty256KT : Vec16 (Vec16 (List (Nat × Nat))) := Vec16.replicate empty16KT

{GSC.fmt_trie12_split(kt_buckets, "keyTrie", "(Nat × Nat)", "empty16KT", "empty256KT")}

theorem catalogue_complete :
    bwdCheckCatalogue {sec_ctor} (ibmBB72Circuit {sched_lean}) keys buckets keyTrie = true := by
  decide +kernel
{extra_defs}
{lb_thm}

{fmt_witness_def("witness", witness)}

theorem exact_witness_weight_{target_d} :
    let ops := ibmBB72Circuit {sched_lean}
    let res := execFwd {sec_ctor} ops (List.zipWith (opFaultMask {sec_ctor}) ops witness) 0 0
    physWeight witness = {target_d} ∧ sparsifyDet res.2 = 0 ∧ {obs_fn} res.1 ≠ 0 := by
  have h1 : physWeightTR witness 0 = {target_d} := by decide +kernel
  have h2 : let res := execFwdHist {sec_ctor} (ibmBB72Circuit {sched_lean}) witness 0 0
      sparsifyDet res.2 = 0 ∧ {obs_fn} res.1 ≠ 0 := by decide +kernel
  rw [physWeightTR_eq, Nat.add_zero] at h1
  rw [execFwdHist_eq] at h2
  exact ⟨h1, h2⟩

end {ns_sub}
'''
            blocks.append(block)
            stats[ns_prefix][sector] = {
                "target_d": target_d,
                "witness_locs": [idx for idx, _ in witness],
                "gen_sec": round(time.perf_counter() - ts, 3),
            }

    src = f'''/-
Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.
Schedule-auditor exact circuit-distance suite for three valid depth-7 BB72 hook-error
schedules (`hookD5Schedule` d=5, `hookD4Schedule` d=4, `comparisonD3Schedule` d=3),
certifying BOTH exact lower bounds AND explicit minimal-weight physical witnesses
in BOTH X-error and Z-error sectors (`R = 6`).
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import BB72CircuitDistance.BitOps
import BB72CircuitDistance.BB72Code
import BB72CircuitDistance.Circuit
import BB72CircuitDistance.SearchCore

namespace BB72CircuitDistance

private def sparseFaultsAux (entries : List (Nat × PhysFault)) : Nat → List PhysFault → List PhysFault
  | 0, acc => acc
  | n + 1, acc =>
    let f := match entries.find? (fun p => p.1 == n) with
      | some (_, f) => f
      | none => PhysFault.none
    sparseFaultsAux entries n (f :: acc)

private def sparseFaults (len : Nat) (entries : List (Nat × PhysFault)) : List PhysFault :=
  sparseFaultsAux entries len []

private def physWeightTR : List PhysFault → Nat → Nat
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
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hf]; exact ih acc
    · simp only [↓reduceIte, List.filter_cons, hf, List.length_cons]
      rw [ih (acc + 1)]; unfold physWeight; omega

private def execFwdHist (sec : Sector) : List Op → List PhysFault → Nat → Nat → Nat × Nat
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

{chr(10).join(blocks)}

end BB72CircuitDistance
'''
    out_path = ROOT / "BB72CircuitDistance" / "ScheduleSuite.lean"
    out_path.write_text(src)
    nbytes = len(src.encode("utf-8"))
    tot = round(time.perf_counter() - t0, 3)
    print(f"Wrote {out_path} ({nbytes:,} bytes) in {tot}s: {stats}")
    return {"bytes": nbytes, "gen_sec": tot, "schedules": stats}


def main():
    t0 = time.perf_counter()
    lx, lz = A.css_logicals(A.HX_MASKS, A.HZ_MASKS, 72)

    # Extract reference key orderings matching SectorXCert.lean & SectorZCert.lean
    _, _, _, groups_x6, _ = collect_groups("X", 6, A.STANDARD_SCHED, lx, lz)
    ref_keys_X, _, _, _ = build_ordered_orbits("X", 6, groups_x6, lx, lz)
    _, _, _, groups_z6, _ = collect_groups("Z", 6, A.STANDARD_SCHED, lx, lz)
    ref_keys_Z, _, _, _ = build_ordered_orbits("Z", 6, groups_z6, lx, lz)

    out_stats = {
        "CertR3": gen_multi_round_module(3, lx, lz, ref_keys_X, ref_keys_Z),
        "CertR12": gen_multi_round_module(12, lx, lz, ref_keys_X, ref_keys_Z),
        "AltD6Cert": gen_alt_d6_module(lx, lz),
        "ScheduleSuite": gen_schedule_suite_module(lx, lz),
        "total_gen_sec": round(time.perf_counter() - t0, 3),
    }
    stats_path = ROOT / "manifests" / "phase2_cert_stats.json"
    stats_path.write_text(json.dumps(out_stats, indent=2) + "\n")
    print(f"\nAll Phase 2 certificates generated in {out_stats['total_gen_sec']}s -> {stats_path}")


if __name__ == "__main__":
    main()
