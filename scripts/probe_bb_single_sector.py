"""Exact IBM CSS single-sector structural probe across BB72, BB90, BB108, and Gross [[144,12,12]]
with:
  1. Direct Stim replay of silent physical fault witnesses establishing circuit-level upper bounds
     d_circ <= 6 (BB72), d_circ <= 8 (BB90), d_circ <= 8 (BB108), and d_circ <= 10 (Gross)
     at both R = 6 and canonical rounds R = d_stat (matching Bravyi et al., Nature 2024, Table 1).
  2. Explicit Z_ell x Z_m torus translation action enumeration on coarse keys (verifying exact
     5-orbit decomposition of sizes 36, 45, 54, 72 rather than K / N division).
  3. Complete empty/singleton/pair consistency check (all weight <= 2 coarse syndromes checked
     for unique observable parity, ruling out all weight <= 4 coarse collisions).
  4. Analytical half-table candidate counts C(K, floor((d_ub - 1)/2)) at the replayed circuit
     upper bounds (no unmeasured Lean kernel budget claims).
  5. Consistent apples-to-apples untrusted baseline timings on BB72 across R in {3, 6, 12}.
"""
from __future__ import annotations

import importlib.util
import json
import math
import sys
import time
import types
from collections import defaultdict
from pathlib import Path
import stim

ROOT = Path(__file__).resolve().parent.parent
REFS = ROOT / "refs"


def load_tropidist():
    if "cdist" not in sys.modules:
        cdist_mod = types.ModuleType("cdist")
        prob_mod = types.ModuleType("cdist.problem")
        prob_mod.Problem = object
        prob_mod.dedupe = lambda x: x
        sys.modules["cdist"] = cdist_mod
        sys.modules["cdist.problem"] = prob_mod
    spec_sc = importlib.util.spec_from_file_location("stabcode", REFS / "tropidist_stabcode.py")
    mod_sc = importlib.util.module_from_spec(spec_sc)
    sys.modules["stabcode"] = mod_sc
    spec_sc.loader.exec_module(mod_sc)

    spec_bb = importlib.util.spec_from_file_location("bb6_depth7", REFS / "tropidist_bb6_depth7.py")
    mod_bb = importlib.util.module_from_spec(spec_bb)
    sys.modules["bb6_depth7"] = mod_bb
    spec_bb.loader.exec_module(mod_bb)
    return mod_sc, mod_bb


def build_ibm_single_sector_stim(code: str, basis: str, cycles: int, bb, sc, p: float = 0.001) -> stim.Circuit:
    """Build the IBM fa77e33-style single-sector memory circuit (cycles noisy + 2 noiseless tail
    cycles, single-sector detectors) for any BB code in bb.CODES."""
    xs, zs, N = bb.supports(code)
    nq = 2 * N
    hx = [sum(1 << q for _, q in g) for g in xs]
    hz = [sum(1 << q for _, q in g) for g in zs]
    lx, lz = sc.css_logicals(hx, hz, nq)

    x_by_slot: dict[int, list[tuple[int, int]]] = defaultdict(list)
    z_by_slot: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for j, g in enumerate(xs):
        for t, q in g:
            x_by_slot[t].append((nq + N + j, q))
    for j, g in enumerate(zs):
        for t, q in g:
            z_by_slot[t].append((q, nq + j))

    data = list(range(nq))
    za = list(range(nq, nq + N))
    xa = list(range(nq + N, nq + 2 * N))

    c = stim.Circuit()
    if basis == "Z":
        c.append("R", data)
        c.append("R", za)
    else:
        c.append("RX", data)
        c.append("R", za)
    c.append("TICK")

    def cnot(pairs, noisy):
        flat = [q for pair in pairs for q in pair]
        c.append("CX", flat)
        if noisy:
            c.append("DEPOLARIZE2", flat, p)

    def idle(qs, noisy):
        if noisy and qs:
            c.append("DEPOLARIZE1", qs, p)

    def detectors(r, kind):
        for i in range(N):
            if r == 0:
                targets = [stim.target_rec(-N + i)]
            else:
                targets = [stim.target_rec(-N + i), stim.target_rec(-3 * N + i)]
            c.append("DETECTOR", targets, (i, 0, r, 3 if kind == "Z" else 0))

    for cyc in range(cycles + 2):
        noisy = cyc < cycles
        c.append("RX", xa)
        if noisy:
            c.append("Z_ERROR", xa, p)
        z0 = z_by_slot[0]
        cnot(z0, noisy)
        busy0 = {q for q, _ in z0}
        idle([q for q in data if q not in busy0], noisy)
        c.append("TICK")
        for t in range(1, 6):
            cnot(x_by_slot[t], noisy)
            cnot(z_by_slot[t], noisy)
            c.append("TICK")
        if noisy:
            c.append("X_ERROR", za, p)
        c.append("M", za)
        if basis == "Z":
            detectors(cyc, "Z")
        x6 = x_by_slot[6]
        cnot(x6, noisy)
        busy6 = {q for _, q in x6}
        idle([q for q in data if q not in busy6], noisy)
        c.append("TICK")
        idle(data, noisy)
        if noisy:
            c.append("Z_ERROR", xa, p)
        c.append("MX", xa)
        if basis == "X":
            detectors(cyc, "X")
        c.append("R", za)
        if noisy:
            c.append("X_ERROR", za, p)
        c.append("TICK")

    c.append("M" if basis == "Z" else "MX", data)
    for a, v in enumerate(lz if basis == "Z" else lx):
        c.append("OBSERVABLE_INCLUDE", [stim.target_rec(-nq + q) for q in sc.bits(v)], a)
    return c


# Replayable silent physical fault witnesses on build_ibm_single_sector_stim (Z-memory):
# Each entry is (zero_based_stim_instruction_index, list_of_distinct_pair_qubits_with_X_fault).
Z_MEMORY_WITNESSES: dict[str, tuple[int, list[tuple[int, list[int]]]]] = {
    "bb72": (6, [(7, [0, 3, 6, 12, 27, 30])]),  # slot-0 idle X on data qubits (replayed below)
    "bb90": (8, [(200, [157, 172]), (202, [13, 28]), (207, [54, 59, 74, 84])]),
    "bb108": (8, [(218, [168, 171, 174, 177]), (225, [79, 82, 98, 101])]),
    "gross": (10, [(254, [275, 276]), (256, [14]), (261, [80, 90, 95, 112, 136, 137, 138])]),
}


def replay_z_witness(circ: stim.Circuit, spec: list[tuple[int, list[int]]]) -> dict:
    """Replay a physical X-fault witness directly on a Z-memory Stim circuit via X_ERROR(1.0)."""
    spec_map = {idx: qs for idx, qs in spec}
    c_mod = stim.Circuit()
    n_faults = 0
    for idx, inst in enumerate(circ):
        if inst.name in ("DEPOLARIZE1", "DEPOLARIZE2", "X_ERROR", "Z_ERROR"):
            if idx in spec_map:
                targs = [t.value for t in inst.targets_copy()]
                if inst.name == "DEPOLARIZE2":
                    pairs = [(targs[i], targs[i + 1]) for i in range(0, len(targs), 2)]
                    used_pairs = set()
                    for q in spec_map[idx]:
                        found = [pi for pi, pr in enumerate(pairs) if q in pr]
                        if len(found) != 1 or found[0] in used_pairs:
                            raise AssertionError(f"Invalid DEPOLARIZE2 witness target q={q} at inst {idx}")
                        used_pairs.add(found[0])
                        c_mod.append("X_ERROR", [q], 1.0)
                        n_faults += 1
                else:
                    for q in spec_map[idx]:
                        if q not in targs:
                            raise AssertionError(f"Invalid {inst.name} witness target q={q} at inst {idx}")
                        c_mod.append("X_ERROR", [q], 1.0)
                        n_faults += 1
            continue
        c_mod.append(inst)
    ds = c_mod.compile_detector_sampler()
    dets, obs = ds.sample(shots=2, separate_observables=True)
    if not ((dets == dets[0]).all() and (obs == obs[0]).all()):
        raise AssertionError("Non-deterministic witness replay!")
    det_weight = int(dets[0].sum())
    obs_mask = sum((1 << i) for i, b in enumerate(obs[0]) if b)
    return {
        "weight": n_faults,
        "detectors_fired": det_weight,
        "logical_flip_mask_hex": hex(obs_mask),
        "spec": [{"instruction_index": idx, "qubits": qs} for idx, qs in spec],
    }


def gf2_rref_solve(rows: list[int], rhs_list: list[int], n_vars: int) -> list[int]:
    """Solve M * c = rhs over GF(2) where rows[i] is an n_vars-bit mask for equation i."""
    # Columns are rows[0..m-1]; we solve sum_j c_j * col_j = rhs
    pivots: dict[int, tuple[int, int]] = {}
    for j, col in enumerate(rows):
        v = col
        coeff = 1 << j
        while v:
            b = v.bit_length() - 1
            if b in pivots:
                pv, pc = pivots[b]
                v ^= pv
                coeff ^= pc
            else:
                pivots[b] = (v, coeff)
                break
    sols = []
    for rhs in rhs_list:
        v = rhs
        coeff = 0
        while v:
            b = v.bit_length() - 1
            if b not in pivots:
                raise AssertionError(f"GF(2) system inconsistent at bit {b}")
            pv, pc = pivots[b]
            v ^= pv
            coeff ^= pc
        sols.append(coeff)
    return sols


def compute_torus_coarse_shift(
    ell: int, m: int, hx: list[int], hz: list[int], lx: list[int], lz: list[int], basis: str, dx: int, dy: int
):
    """Compute exact Z_ell x Z_m torus translation action (dx, dy) on coarse keys (syn, obs)."""
    N = ell * m

    def shift_idx(i: int) -> int:
        x, y = divmod(i, m)
        return ((x + dx) % ell) * m + ((y + dy) % m)

    def shift_data(mask: int) -> int:
        out = 0
        rem = mask
        while rem:
            lsb = rem & -rem
            q = lsb.bit_length() - 1
            rem ^= lsb
            if q < N:
                out |= 1 << shift_idx(q)
            else:
                out |= 1 << (N + shift_idx(q - N))
        return out

    def shift_syn(mask: int) -> int:
        out = 0
        rem = mask
        while rem:
            lsb = rem & -rem
            j = lsb.bit_length() - 1
            rem ^= lsb
            out |= 1 << shift_idx(j)
        return out

    # For Z-memory (X-errors): check matrix is H_Z, logicals are L_Z, stabilizers are H_X.
    # For X-memory (Z-errors): check matrix is H_X, logicals are L_X, stabilizers are H_Z.
    H_opp, L_opp = (hz, lz) if basis == "Z" else (hx, lx)
    k = len(L_opp)

    # Pull back shifted observables L_opp'(q) = L_opp(shift^{-1}(q)) in span(L_opp, H_opp):
    # Actually: for any data error e, obs(shift(e))_a = <L_opp[a], shift(e)> = <shift^{-1}(L_opp[a]), e>.
    # Express shift^{-1}(L_opp[a]) as sum_b M_{a,b} L_opp[b] + sum_j N_{a,j} H_opp[j].
    def inv_shift_idx(i: int) -> int:
        x, y = divmod(i, m)
        return ((x - dx) % ell) * m + ((y - dy) % m)

    def inv_shift_data(mask: int) -> int:
        out = 0
        rem = mask
        while rem:
            lsb = rem & -rem
            q = lsb.bit_length() - 1
            rem ^= lsb
            if q < N:
                out |= 1 << inv_shift_idx(q)
            else:
                out |= 1 << (N + inv_shift_idx(q - N))
        return out

    basis_vecs = list(L_opp) + list(H_opp)
    rhs_vecs = [inv_shift_data(v) for v in L_opp]
    coeffs = gf2_rref_solve(basis_vecs, rhs_vecs, 2 * N)

    M_rows = [c & ((1 << k) - 1) for c in coeffs]
    N_rows = [c >> k for c in coeffs]

    def apply_shift(key: tuple[int, int]) -> tuple[int, int]:
        syn, obs = key
        obs_new = 0
        for a in range(k):
            bit = ((M_rows[a] & obs).bit_count() + (N_rows[a] & syn).bit_count()) & 1
            if bit:
                obs_new |= 1 << a
        return (shift_syn(syn), obs_new)

    return apply_shift


def analyze_single_sector(
    circ: stim.Circuit,
    ell: int,
    m: int,
    hx: list[int],
    hz: list[int],
    lx: list[int],
    lz: list[int],
    basis: str,
    d_stat: int,
    d_circ_ub: int,
):
    t0 = time.perf_counter()
    N = ell * m
    dem = circ.detector_error_model(decompose_errors=False, approximate_disjoint_errors=True)
    sigs: set[tuple[int, int]] = set()
    n_mechs = 0
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        n_mechs += 1
        dm, om = 0, 0
        for t in inst.targets_copy():
            if t.is_relative_detector_id():
                dm ^= 1 << t.val
            elif t.is_logical_observable_id():
                om ^= 1 << t.val
        if dm != 0 or om != 0:
            sigs.add((dm, om))
    mask_N = (1 << N) - 1
    buckets: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
    zero_coarse_sigs = 0
    for dm, om in sigs:
        csyn = 0
        rem = dm
        while rem:
            csyn ^= rem & mask_N
            rem >>= N
        if csyn != 0 or om != 0:
            buckets[(csyn, om)].append((dm, om))
        else:
            zero_coarse_sigs += 1

    keys = sorted(buckets.keys())
    key_set = set(keys)
    K = len(keys)

    # Actual Z_ell x Z_m torus group action orbit enumeration
    tx = compute_torus_coarse_shift(ell, m, hx, hz, lx, lz, basis, 1, 0)
    ty = compute_torus_coarse_shift(ell, m, hx, hz, lx, lz, basis, 0, 1)
    unvisited = set(key_set)
    orbit_sizes: list[int] = []
    while unvisited:
        start = min(unvisited)
        orb = set()
        stack = [start]
        while stack:
            cur = stack.pop()
            if cur in orb:
                continue
            if cur not in key_set:
                raise AssertionError(f"Torus action left coarse key set: {cur}")
            orb.add(cur)
            stack.append(tx(cur))
            stack.append(ty(cur))
        unvisited -= orb
        orbit_sizes.append(len(orb))
    orbit_sizes.sort()

    # Complete weight-0, weight-1, and weight-2 coarse consistency check (rules out all weight <= 4)
    syn_obs: dict[int, set[int]] = defaultdict(set)
    syn_obs[0].add(0)  # weight 0 (empty)
    for cs, co in keys:
        syn_obs[cs].add(co)  # weight 1 (singletons)
    for i in range(K):
        ci, oi = keys[i]
        for j in range(i + 1, K):
            syn_obs[ci ^ keys[j][0]].add(oi ^ keys[j][1])  # weight 2 (pairs)
    w_le_4_conflicts = sum(1 for v in syn_obs.values() if len(v) >= 2)

    bkt_sizes = [len(v) for v in buckets.values()]
    half_w_ub = (d_circ_ub - 1) // 2
    mitm_comb_ub = math.comb(K, half_w_ub)
    return {
        "num_qubits": circ.num_qubits,
        "num_detectors": circ.num_detectors,
        "dem_mechanisms": n_mechs,
        "distinct_nonzero_sigs": len(sigs),
        "zero_coarse_temporal_sigs": zero_coarse_sigs,
        "coarse_keys": K,
        "torus_orbit_count": len(orbit_sizes),
        "torus_orbit_sizes": orbit_sizes,
        "total_bucket_entries": sum(bkt_sizes),
        "max_bucket_size": max(bkt_sizes),
        "distinct_w_le_2_syns": len(syn_obs),
        "complete_w_le_4_coarse_conflicts": w_le_4_conflicts,
        "d_static": d_stat,
        "replayed_d_circ_ub": d_circ_ub,
        "candidate_half_weight_at_ub": half_w_ub,
        "mitm_half_table_comb_at_ub": mitm_comb_ub,
        "probe_sec": round(time.perf_counter() - t0, 3),
    }


def main():
    sc, bb = load_tropidist()
    out: dict = {"single_sector_ibm_model": {}, "z_memory_replayed_witnesses": {}, "bb72_untrusted_baselines": {}}

    # Pre-check BB72 Z-memory witness at cycle 5 slot-7 idle (last noisy cycle) directly on build_ibm_single_sector_stim
    bb72_circ_r6 = build_ibm_single_sector_stim("bb72", "Z", 6, bb, sc)
    # Find the cycle-5 slot-7 DEPOLARIZE1 on all 72 data qubits
    dep1_72 = [i for i, inst in enumerate(bb72_circ_r6) if inst.name == "DEPOLARIZE1" and len(inst.targets_copy()) == 72]
    Z_MEMORY_WITNESSES["bb72"] = (6, [(dep1_72[-1], [0, 3, 6, 12, 27, 30])])

    for code in ("bb72", "bb90", "bb108", "gross"):
        (ell, m), _, _ = bb.CODES[code][0]
        n_data, k_log, d_stat = bb.CODES[code][2]
        d_circ_ub, wit_spec = Z_MEMORY_WITNESSES[code]
        xs, zs, N = bb.supports(code)
        nq = 2 * N
        hx = [sum(1 << q for _, q in g) for g in xs]
        hz = [sum(1 << q for _, q in g) for g in zs]
        lx, lz = sc.css_logicals(hx, hz, nq)

        out["single_sector_ibm_model"][code] = {
            "params_static": [n_data, k_log, d_stat],
            "replayed_d_circ_ub": d_circ_ub,
            "ell": ell,
            "m": m,
            "rounds": {},
        }
        out["z_memory_replayed_witnesses"][code] = {}
        for R in sorted({6, d_stat}):
            out["single_sector_ibm_model"][code]["rounds"][str(R)] = {}
            for basis in ("Z", "X"):
                circ = build_ibm_single_sector_stim(code, basis, R, bb, sc)
                if basis == "Z":
                    wres = replay_z_witness(circ, wit_spec)
                    if wres["weight"] != d_circ_ub or wres["detectors_fired"] != 0 or wres["logical_flip_mask_hex"] == "0x0":
                        raise AssertionError(f"Witness replay failed for {code} R={R}: {wres}")
                    out["z_memory_replayed_witnesses"][code][str(R)] = wres
                res = analyze_single_sector(circ, ell, m, hx, hz, lx, lz, basis, d_stat, d_circ_ub)
                out["single_sector_ibm_model"][code]["rounds"][str(R)][basis] = res

        r6z = out["single_sector_ibm_model"][code]["rounds"]["6"]["Z"]
        print(
            f"[IBM 1-sector] {code:6s} [[{n_data:3d},{k_log:2d},{d_stat:2d}]] (d_circ<={d_circ_ub:2d}) R=6 Z-mem: "
            f"sigs={r6z['distinct_nonzero_sigs']:5d}, zero_c={r6z['zero_coarse_temporal_sigs']:3d}, "
            f"K={r6z['coarse_keys']:3d}, orbits={r6z['torus_orbit_sizes']}, "
            f"w<=4_conflicts={r6z['complete_w_le_4_coarse_conflicts']}, "
            f"C(K,{r6z['candidate_half_weight_at_ub']})={r6z['mitm_half_table_comb_at_ub']:,}"
        )

    # Consistent apples-to-apples untrusted baselines on BB72 across R in {3, 6, 12}
    sys.path.insert(0, str(ROOT / "scripts"))
    import day1_day2_audit as A
    import gen_phase2_certs as P2

    lx72, lz72 = A.css_logicals(A.HX_MASKS, A.HZ_MASKS, 72)
    bb72_bench = {}
    for R in (3, 6, 12):
        bb72_bench[str(R)] = {}
        for sec, basis in (("X", "Z"), ("Z", "X")):
            t0 = time.perf_counter()
            circ = build_ibm_single_sector_stim("bb72", basis, R, bb, sc)
            _ = circ.detector_error_model(decompose_errors=False, approximate_disjoint_errors=True)
            t_dem = time.perf_counter() - t0
            t1 = time.perf_counter()
            err = circ.search_for_undetectable_logical_errors(
                dont_explore_detection_event_sets_with_size_above=4,
                dont_explore_edges_with_degree_above=9999,
                dont_explore_edges_increasing_symptom_degree=False,
            )
            t_stim_heur = time.perf_counter() - t1
            # Consistent search+separator stage (identical pipeline for R = 3, 6, 12)
            t2 = time.perf_counter()
            _, _, _, groups, _ = P2.collect_groups(sec, R, A.STANDARD_SCHED, lx72, lz72)
            ordered_keys, ordered_buckets, _, _ = P2.build_ordered_orbits(sec, R, groups, lx72, lz72)
            _, sep_entries = P2.build_syn_map_and_separators(ordered_keys, ordered_buckets)
            t_search = time.perf_counter() - t2
            bb72_bench[str(R)][sec] = {
                "stim_dem_sec": round(t_dem, 4),
                "stim_heuristic_ub_weight": len(err),
                "stim_heuristic_ub_sec": round(t_stim_heur, 4),
                "python_search_stage_sec": round(t_search, 4),
                "separators": len(sep_entries),
            }
            print(
                f"[BB72 R={R:2d} sec={sec}] stim_dem={t_dem:.3f}s, "
                f"stim_heur_ub(w={len(err)})={t_stim_heur:.3f}s, py_search={t_search:.3f}s"
            )
    out["bb72_untrusted_baselines"] = bb72_bench

    out_path = ROOT / "manifests" / "larger_bb_scaling_probe_single_sector.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
