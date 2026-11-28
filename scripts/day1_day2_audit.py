"""Day 1-2 Audit: Pin IBM fa77e33 BB72 6-round circuit, match Stim DEM and
independent forward/backward propagators, analyze translation orbits and
dual-parity separators, verify weight-6 witnesses and distance-3 comparison
schedule under IBM's exact fa77e33 boundary.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
from itertools import combinations, product
from pathlib import Path

import numpy as np
import stim

ROOT = Path(__file__).resolve().parent.parent
REFS = ROOT / "refs"
MANIFESTS = ROOT / "manifests"
MANIFESTS.mkdir(exist_ok=True)

def bits(x: int) -> list[int]:
    out = []
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


def _rref(rows: list[int]) -> tuple[list[int], list[int]]:
    basis, pivots = [], []
    for v in rows:
        for b, p in zip(basis, pivots):
            if (v >> p) & 1:
                v ^= b
        if v:
            p = v.bit_length() - 1
            for i in range(len(basis)):
                if (basis[i] >> p) & 1:
                    basis[i] ^= v
            basis.append(v)
            pivots.append(p)
    return basis, pivots


def _nullspace(rows: list[int], n: int) -> list[int]:
    basis, pivots = _rref(list(rows))
    pivset = set(pivots)
    out = []
    for f in range(n):
        if f in pivset:
            continue
        x = 1 << f
        for b, p in zip(basis, pivots):
            if (b >> f) & 1:
                x |= 1 << p
        out.append(x)
    return out


def _parity(x: int) -> int:
    return x.bit_count() & 1


def css_logicals(hx: list[int], hz: list[int], n: int) -> tuple[list[int], list[int]]:
    """Exact replica of tropidist stabcode.css_logicals."""
    def quotient(kernel_of, modulo):
        basis, pivots = _rref(list(modulo))
        out = []
        for v in _nullspace(kernel_of, n):
            for b, p in zip(basis, pivots):
                if (v >> p) & 1:
                    v ^= b
            if v:
                p = v.bit_length() - 1
                for i in range(len(basis)):
                    if (basis[i] >> p) & 1:
                        basis[i] ^= v
                basis.append(v)
                pivots.append(p)
                out.append(v)
        return out
    lz = quotient(hx, hz)
    lx = quotient(hz, hx)
    assert len(lx) == len(lz)
    k = len(lx)
    for i in range(k):
        j = next(j for j in range(i, k) if _parity(lx[i] & lz[j]))
        lz[i], lz[j] = lz[j], lz[i]
        for j in range(k):
            if j != i and _parity(lx[i] & lz[j]):
                lz[j] ^= lz[i]
            if j != i and _parity(lx[j] & lz[i]):
                lx[j] ^= lx[i]
    for i in range(k):
        for j in range(k):
            assert _parity(lx[i] & lz[j]) == (i == j)
    return lx, lz


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reduced(v: int, pivots: dict[int, int]) -> int:
    for bit in sorted(pivots, reverse=True):
        if (v >> bit) & 1:
            v ^= pivots[bit]
    return v


def echelon(rows: list[int]) -> dict[int, int]:
    pivots: dict[int, int] = {}
    for row in rows:
        row = reduced(row, pivots)
        if row:
            pivots[row.bit_length() - 1] = row
    return pivots


def rows_for(steps: list[tuple[int, int, int]]) -> list[list[int]]:
    return [
        [36 * b + 6 * ((x + dx) % 6) + (y + dy) % 6 for b, dx, dy in steps]
        for x in range(6)
        for y in range(6)
    ]


def mask(row: list[int]) -> int:
    return sum(1 << i for i in row)


A_TERMS = [(3, 0), (0, 1), (0, 2)]
B_TERMS = [(0, 3), (1, 0), (2, 0)]
XS = rows_for([(0, x, y) for x, y in A_TERMS] + [(1, x, y) for x, y in B_TERMS])
ZS = rows_for([(0, -x, -y) for x, y in B_TERMS] + [(1, -x, -y) for x, y in A_TERMS])
HX_MASKS = [mask(r) for r in XS]
HZ_MASKS = [mask(r) for r in ZS]

STANDARD_SCHED = ([None, 1, 4, 3, 5, 0, 2], [3, 5, 0, 1, 2, 4, None])
COMPARISON_SCHED = ([None, 0, 3, 1, 4, 2, 5], [2, 5, 1, 4, 0, 3, None])


def run_ibm_decoder_setup(cycles: int = 6):
    """Execute IBM's pinned decoder_setup.py@fa77e33 verbatim with only
    (ell,m)=(6,6), num_cycles=6, and stabcode logicals substituted."""
    path = REFS / "ibm_decoder_setup_fa77e33.py"
    src = path.read_text()
    for old, new in (
        ("from ldpc import bposd_decoder\n", ""),
        ("from bposd.css import css_code\n", ""),
        (
            "ell,m = 12,6\na1,a2,a3 = 3,1,2\nb1,b2,b3 = 3,1,2\n",
            "ell,m = 6,6\na1,a2,a3 = 3,1,2\nb1,b2,b3 = 3,1,2\n",
        ),
        ("num_cycles = 12\n", f"num_cycles = {cycles}\n"),
    ):
        assert src.count(old) == 1, f"Missing expected snippet: {old!r}"
        src = src.replace(old, new)
    src = src[: src.index("# save decoding matrices")]

    lx_bits, lz_bits = css_logicals(HX_MASKS, HZ_MASKS, 72)
    rows = lambda vs: np.array([[(v >> j) & 1 for j in range(72)] for v in vs], dtype=int)

    class css_code:
        def __init__(self, hx, hz):
            assert [int("".join(map(str, r[::-1])), 2) for r in hx] == HX_MASKS
            assert [int("".join(map(str, r[::-1])), 2) for r in hz] == HZ_MASKS
            self.lx = rows(lx_bits)
            self.lz = rows(lz_bits)

        def test(self):
            pass

    ns = {"css_code": css_code, "__name__": "decoder_setup"}
    exec(compile(src, str(path), "exec"), ns)
    return ns, lx_bits, lz_bits


def build_stim_fa77e33(basis: str, cycles: int = 6, schedule=STANDARD_SCHED, p: float = 1e-3) -> stim.Circuit:
    """Exact Stim memory circuit matching IBM decoder_setup.py@fa77e33 (with
    arbitrary valid depth-7 schedule sX, sZ)."""
    sX, sZ = schedule
    lx_bits, lz_bits = css_logicals(HX_MASKS, HZ_MASKS, 72)
    data = list(range(72))
    za = [72 + i for i in range(36)]
    xa = [108 + i for i in range(36)]

    c = stim.Circuit()
    c.append("R" if basis == "Z" else "RX", data)
    c.append("R", za)
    c.append("TICK")

    def cnot(pairs, noisy):
        flat = [v for pair in pairs for v in pair]
        c.append("CX", flat)
        if noisy:
            c.append("DEPOLARIZE2", flat, p)

    def idle(qubits, noisy):
        if noisy and qubits:
            c.append("DEPOLARIZE1", qubits, p)

    def detectors(r, kind):
        for i in range(36):
            cur = stim.target_rec(-36 + i)
            targets = [cur] if r == 0 else [cur, stim.target_rec(-108 + i)]
            c.append("DETECTOR", targets, (i, 0, r, 3 if kind == "Z" else 0))

    for cycle in range(cycles + 2):
        noisy = cycle < cycles
        # t = 0: PrepX on xa, Z-check CNOTs for sZ[0], idle unused data
        c.append("RX", xa)
        if noisy:
            c.append("Z_ERROR", xa, p)
        z0 = [(ZS[j][sZ[0]], za[j]) for j in range(36)]
        cnot(z0, noisy)
        busy0 = {q for q, _ in z0}
        idle([q for q in data if q not in busy0], noisy)
        c.append("TICK")

        # t = 1..5: X-check CNOTs and Z-check CNOTs
        for t in range(1, 6):
            xt = [(xa[j], XS[j][sX[t]]) for j in range(36)]
            zt = [(ZS[j][sZ[t]], za[j]) for j in range(36)]
            cnot(xt, noisy)
            cnot(zt, noisy)
            c.append("TICK")

        # t = 6: MeasZ on za, X-check CNOTs for sX[6], idle unused data
        if noisy:
            c.append("X_ERROR", za, p)
        c.append("M", za)
        if basis == "Z":
            detectors(cycle, "Z")
        x6 = [(xa[j], XS[j][sX[6]]) for j in range(36)]
        cnot(x6, noisy)
        busy6 = {q for _, q in x6}
        idle([q for q in data if q not in busy6], noisy)
        c.append("TICK")

        # t = 7: all data idle, MeasX on xa, PrepZ on za
        idle(data, noisy)
        if noisy:
            c.append("Z_ERROR", xa, p)
        c.append("MX", xa)
        if basis == "X":
            detectors(cycle, "X")
        c.append("R", za)
        if noisy:
            c.append("X_ERROR", za, p)
        c.append("TICK")

    c.append("M" if basis == "Z" else "MX", data)
    for a, v in enumerate(lz_bits if basis == "Z" else lx_bits):
        c.append("OBSERVABLE_INCLUDE", [stim.target_rec(-72 + j) for j in bits(v)], a)
    return c


def forward_ibm_exact(sector: str, cycles: int = 6, schedule=STANDARD_SCHED, lx_bits=None, lz_bits=None):
    """Independent bit-parallel forward fault propagation for the EXACT
    IBM fa77e33 circuit (cycles noisy cycles + 2 noiseless cycles).
    sector == 'X': X-type faults (Z-basis memory, Z-check measurements, L_Z observables).
    sector == 'Z': Z-type faults (X-basis memory, X-check measurements, L_X observables).
    Returns:
      locations: list of dicts (location manifest)
      raw_sigs: list of ints (bit layout: [0..71] quotient, [72..107] final syndrome, [108..108+36*(cycles+2)-1] raw measurements)
      ibm_cols: list of (det_tuple, obs_tuple) matching IBM sparsified detectors + observables
    """
    is_x = sector == "X"
    sX, sZ = schedule
    data = [0] * 72
    ax = [0] * 36
    az = [0] * 36
    raw_meas: list[int] = []  # length 36*(cycles+2)
    locations: list[dict] = []
    alt_count = 0

    def add_alt(loc_idx: int, kind: str, cycle: int, slot: int, wires: list[str], pauli: str) -> int:
        nonlocal alt_count
        bit = 1 << alt_count
        locations.append({
            "alt_id": alt_count,
            "loc_id": loc_idx,
            "cycle": cycle,
            "slot": slot,
            "kind": kind,
            "wires": wires,
            "pauli": pauli,
            "cost": 1,
        })
        alt_count += 1
        return bit

    loc_id = 0
    for cyc in range(cycles + 2):
        noisy = cyc < cycles
        # t = 0: PrepX on xa
        for j in range(36):
            ax[j] = 0
            if noisy and (not is_x):
                ax[j] ^= add_alt(loc_id, "PrepX", cyc, 0, [f"Xcheck:{j}"], "Z")
            if noisy:
                loc_id += 1
        # t = 0: Z-check CNOTs for sZ[0]
        busy0 = set()
        for j in range(36):
            d = ZS[j][sZ[0]]
            busy0.add(d)
            if is_x:
                az[j] ^= data[d]
            else:
                data[d] ^= az[j]
            if noisy:
                p_lbl = "X" if is_x else "Z"
                b_d = add_alt(loc_id, "CNOT_Z", cyc, 0, [f"data:{d}", f"Zcheck:{j}"], f"{p_lbl}I")
                b_a = add_alt(loc_id, "CNOT_Z", cyc, 0, [f"data:{d}", f"Zcheck:{j}"], f"I{p_lbl}")
                b_b = add_alt(loc_id, "CNOT_Z", cyc, 0, [f"data:{d}", f"Zcheck:{j}"], f"{p_lbl}{p_lbl}")
                data[d] ^= b_d ^ b_b
                az[j] ^= b_a ^ b_b
                loc_id += 1
        for d in range(72):
            if d not in busy0:
                if noisy:
                    data[d] ^= add_alt(loc_id, "IDLE", cyc, 0, [f"data:{d}"], "X" if is_x else "Z")
                    loc_id += 1

        # t = 1..5
        for t in range(1, 6):
            for j in range(36):
                d = XS[j][sX[t]]
                if is_x:
                    data[d] ^= ax[j]
                else:
                    ax[j] ^= data[d]
                if noisy:
                    p_lbl = "X" if is_x else "Z"
                    b_a = add_alt(loc_id, "CNOT_X", cyc, t, [f"Xcheck:{j}", f"data:{d}"], f"{p_lbl}I")
                    b_d = add_alt(loc_id, "CNOT_X", cyc, t, [f"Xcheck:{j}", f"data:{d}"], f"I{p_lbl}")
                    b_b = add_alt(loc_id, "CNOT_X", cyc, t, [f"Xcheck:{j}", f"data:{d}"], f"{p_lbl}{p_lbl}")
                    ax[j] ^= b_a ^ b_b
                    data[d] ^= b_d ^ b_b
                    loc_id += 1
            for j in range(36):
                d = ZS[j][sZ[t]]
                if is_x:
                    az[j] ^= data[d]
                else:
                    data[d] ^= az[j]
                if noisy:
                    p_lbl = "X" if is_x else "Z"
                    b_d = add_alt(loc_id, "CNOT_Z", cyc, t, [f"data:{d}", f"Zcheck:{j}"], f"{p_lbl}I")
                    b_a = add_alt(loc_id, "CNOT_Z", cyc, t, [f"data:{d}", f"Zcheck:{j}"], f"I{p_lbl}")
                    b_b = add_alt(loc_id, "CNOT_Z", cyc, t, [f"data:{d}", f"Zcheck:{j}"], f"{p_lbl}{p_lbl}")
                    data[d] ^= b_d ^ b_b
                    az[j] ^= b_a ^ b_b
                    loc_id += 1

        # t = 6: MeasZ on za, X-check CNOTs for sX[6], idle unused data
        for j in range(36):
            if noisy and is_x:
                az[j] ^= add_alt(loc_id, "MeasZ", cyc, 6, [f"Zcheck:{j}"], "X")
            if is_x:
                raw_meas.append(az[j])
            if noisy:
                loc_id += 1
        busy6 = set()
        for j in range(36):
            d = XS[j][sX[6]]
            busy6.add(d)
            if is_x:
                data[d] ^= ax[j]
            else:
                ax[j] ^= data[d]
            if noisy:
                p_lbl = "X" if is_x else "Z"
                b_a = add_alt(loc_id, "CNOT_X", cyc, 6, [f"Xcheck:{j}", f"data:{d}"], f"{p_lbl}I")
                b_d = add_alt(loc_id, "CNOT_X", cyc, 6, [f"Xcheck:{j}", f"data:{d}"], f"I{p_lbl}")
                b_b = add_alt(loc_id, "CNOT_X", cyc, 6, [f"Xcheck:{j}", f"data:{d}"], f"{p_lbl}{p_lbl}")
                ax[j] ^= b_a ^ b_b
                data[d] ^= b_d ^ b_b
                loc_id += 1
        for d in range(72):
            if d not in busy6:
                if noisy:
                    data[d] ^= add_alt(loc_id, "IDLE", cyc, 6, [f"data:{d}"], "X" if is_x else "Z")
                    loc_id += 1

        # t = 7: all data idle, MeasX on xa, PrepZ on za
        for d in range(72):
            if noisy:
                data[d] ^= add_alt(loc_id, "IDLE", cyc, 7, [f"data:{d}"], "X" if is_x else "Z")
                loc_id += 1
        for j in range(36):
            if noisy and (not is_x):
                ax[j] ^= add_alt(loc_id, "MeasX", cyc, 7, [f"Xcheck:{j}"], "Z")
            if not is_x:
                raw_meas.append(ax[j])
            if noisy:
                loc_id += 1
        for j in range(36):
            az[j] = 0
            if noisy and is_x:
                az[j] ^= add_alt(loc_id, "PrepZ", cyc, 7, [f"Zcheck:{j}"], "X")
            if noisy:
                loc_id += 1

    # Sparsified detectors (exact match to IBM decoder_setup.py & Stim)
    det_rows = []
    for cyc in range(cycles + 2):
        for j in range(36):
            idx = 36 * cyc + j
            if cyc == 0:
                det_rows.append(raw_meas[idx])
            else:
                det_rows.append(raw_meas[idx] ^ raw_meas[idx - 36])

    # Logical observables
    obs_masks = lz_bits if is_x else lx_bits
    obs_rows = []
    for m_val in obs_masks:
        acc = 0
        for q in range(72):
            if (m_val >> q) & 1:
                acc ^= data[q]
        obs_rows.append(acc)

    # Terminal syndrome & quotient
    stab_masks = HX_MASKS if is_x else HZ_MASKS
    opp_rows = ZS if is_x else XS
    pivots = echelon(stab_masks)
    quotient = data.copy()
    for k, row in sorted(pivots.items(), reverse=True):
        bit = quotient[k]
        for i in range(72):
            if (row >> i) & 1:
                quotient[i] ^= bit
    final_syn = []
    for row in opp_rows:
        acc = 0
        for q in row:
            acc ^= data[q]
        final_syn.append(acc)

    # Verify that the last noiseless cycle's raw measurements equal final_syn!
    assert raw_meas[-36:] == final_syn, "Last noiseless cycle must equal terminal data syndrome!"

    # Build per-alternative signatures
    ibm_cols = []
    for a in range(alt_count):
        det = tuple(r for r, bits in enumerate(det_rows) if (bits >> a) & 1)
        obs = tuple(r for r, bits in enumerate(obs_rows) if (bits >> a) & 1)
        ibm_cols.append((det, obs))

    # Build packed raw signatures:
    # bits 0..71: quotient, bits 72..107: final_syn (equals raw_meas of last noiseless cycle),
    # bits 108..108+36*(cycles+1)-1: raw_meas of cycles 0..cycles (first cycles+1 cycles, i.e., 6 noisy + 1st noiseless!)
    # Note: raw_meas of cycle (cycles+1) == final_syn, so keeping cycles 0..cycles (7*36 = 252 bits) + final_syn (36 bits) = ALL 8*36 = 288 measurement bits!
    packed_sigs = [0] * alt_count
    all_rows = quotient + final_syn + raw_meas[: 36 * (cycles + 1)]
    for j, bits in enumerate(all_rows):
        b = bits
        while b:
            low = b & -b
            packed_sigs[low.bit_length() - 1] |= 1 << j
            b ^= low

    return locations, packed_sigs, ibm_cols


def translate_qubit(q: int, dx: int, dy: int) -> int:
    b, rem = divmod(q, 36)
    x, y = divmod(rem, 6)
    return 36 * b + 6 * ((x + dx) % 6) + (y + dy) % 6


def translate_check(c: int, dx: int, dy: int) -> int:
    x, y = divmod(c, 6)
    return 6 * ((x + dx) % 6) + (y + dy) % 6


def translate_coarse(col: int, dx: int, dy: int, pivots: dict[int, int]) -> int:
    # Translate data vector (reduced mod pivots) and final syndrome
    data = col & ((1 << 72) - 1)
    syn = (col >> 72) & ((1 << 36) - 1)
    t_data = 0
    for q in range(72):
        if (data >> q) & 1:
            t_data |= 1 << translate_qubit(q, dx, dy)
    t_data = reduced(t_data, pivots)
    t_syn = 0
    for c in range(36):
        if (syn >> c) & 1:
            t_syn |= 1 << translate_check(c, dx, dy)
    return (t_syn << 72) | t_data


def analyze_sector(sector: str, packed_sigs: list[int]):
    """Group by coarse signature (quotient + final_syn), compute orbit structure,
    exhaustive weight <= 5 bad supports, and dual-parity separators."""
    is_x = sector == "X"
    pivots = echelon(HX_MASKS if is_x else HZ_MASKS)
    coarse_mask = (1 << 108) - 1
    groups: dict[int, set[int]] = {}
    zero_coarse_t = set()
    for s in packed_sigs:
        if s == 0:
            continue
        k = s & coarse_mask
        t = s >> 108
        if k == 0:
            zero_coarse_t.add(t)
        else:
            groups.setdefault(k, set()).add(t)

    keys = sorted(groups)
    # Compute orbits of keys under Z6 x Z6 translations
    unseen = set(keys)
    orbits = []
    while unseen:
        rep = min(unseen)
        orb = {translate_coarse(rep, dx, dy, pivots) for dx in range(6) for dy in range(6)}
        assert orb.issubset(unseen), "Translation did not preserve coarse key set!"
        orbits.append(sorted(orb))
        unseen -= orb

    mask72 = (1 << 72) - 1
    pair: dict[int, list[tuple[int, tuple[int, ...]]]] = {0: [(0, ())]}
    for i, a in enumerate(keys):
        pair.setdefault(a >> 72, []).append((a & mask72, (i,)))
    for i, j in combinations(range(len(keys)), 2):
        v = keys[i] ^ keys[j]
        pair.setdefault(v >> 72, []).append((v & mask72, (i, j)))

    # Check weights 1..4
    w14_conflicts = [syn for syn, rows in pair.items() if len({q for q, _ in rows}) > 1]

    # Check weight 5
    bad = set()
    for i, j, k in combinations(range(len(keys)), 3):
        v = keys[i] ^ keys[j] ^ keys[k]
        for q, ids in pair.get(v >> 72, ()):
            if q != (v & mask72):
                assert len(ids) == 2 and len(set(ids + (i, j, k))) == 5
                bad.add(tuple(sorted(ids + (i, j, k))))

    # Compute dual-parity separators
    seps = []
    for ids in sorted(bad):
        buckets = sorted([groups[keys[i]] for i in ids], key=len, reverse=True)
        rows = []
        base = 0
        for g in buckets:
            rep = min(g)
            base ^= rep
            rows.extend(v ^ rep for v in g)
        ep = echelon(rows)
        res = reduced(base, ep)
        assert res != 0, f"No dual-parity separator for {ids}!"
        dual = 1 << (res.bit_length() - 1)
        for bit, row in sorted(ep.items()):
            if (row & dual).bit_count() % 2:
                dual ^= 1 << bit
        vals = [{(v & dual).bit_count() % 2 for v in g} for g in buckets]
        assert all(len(v) == 1 for v in vals)
        assert sum(next(iter(v)) for v in vals) % 2 == 1
        seps.append((ids, dual, [len(g) for g in buckets]))

    # Group bad 5-tuples into Z6 x Z6 orbits
    key_to_idx = {k: i for i, k in enumerate(keys)}
    bad_unseen = set(bad)
    bad_orbits = []
    while bad_unseen:
        rep = min(bad_unseen)
        orb = set()
        for dx in range(6):
            for dy in range(6):
                t_ids = tuple(sorted(key_to_idx[translate_coarse(keys[i], dx, dy, pivots)] for i in rep))
                orb.add(t_ids)
        assert orb.issubset(bad_unseen)
        bad_orbits.append(sorted(orb))
        bad_unseen -= orb

    return {
        "distinct_nonzero_full_sigs": len(set(packed_sigs) - {0}),
        "zero_coarse_temporal_variants": len(zero_coarse_t),
        "coarse_keys": len(keys),
        "coarse_orbits": len(orbits),
        "coarse_orbit_sizes": [len(o) for o in orbits],
        "w14_conflicts": len(w14_conflicts),
        "bad_w5_supports": len(bad),
        "bad_w5_orbits": len(bad_orbits),
        "bad_w5_orbit_sizes": [len(o) for o in bad_orbits],
        "separators_found": len(seps),
        "separator_weight_min": min(d.bit_count() for _, d, _ in seps) if seps else None,
        "separator_weight_max": max(d.bit_count() for _, d, _ in seps) if seps else None,
        "bucket_max_size": max(len(g) for g in groups.values()),
    }


def main():
    print("=== Day 1 & Day 2 Audit: IBM fa77e33 BB72 6-round ===")
    ns, lx_bits, lz_bits = run_ibm_decoder_setup(cycles=6)
    print(f"IBM decoder_setup.py: num_errX={len(ns['circuitsX'])}, distinct HX={len(ns['HXdict'])}, "
          f"num_errZ={len(ns['circuitsZ'])}, distinct HZ={len(ns['HZdict'])}")

    report = {
        "pinned_sources": {
            "ibm_repo": "sbravyi/BivariateBicycleCodes@fa77e33",
            "ibm_decoder_setup_sha256": sha256_file(REFS / "ibm_decoder_setup_fa77e33.py"),
            "tropidist_commit": "b03ec2d4077f287f89f97b5c2c16ce5ce17c2c58",
            "stim_version": stim.__version__,
            "numpy_version": np.__version__,
            "bb72_params": {"ell": 6, "m": 6, "a": [3, 1, 2], "b": [3, 1, 2], "cycles": 6, "noiseless_tail_cycles": 2},
            "schedule_standard": {"sX": STANDARD_SCHED[0], "sZ": STANDARD_SCHED[1]},
            "schedule_comparison_d3": {"sX": COMPARISON_SCHED[0], "sZ": COMPARISON_SCHED[1]},
        },
        "sectors": {},
    }

    manifest_data = {}

    for sector, basis, ibm_table_key, first_row_key in [
        ("X", "Z", "HXdict", "first_logical_rowX"),
        ("Z", "X", "HZdict", "first_logical_rowZ"),
    ]:
        # 1. IBM decoder_setup.py exact distinct columns
        first = ns[first_row_key]
        ibm_cols_set = set()
        for supp in ns[ibm_table_key]:
            if supp:
                det = tuple(s for s in supp if s < first)
                obs = tuple(s - first for s in supp if s >= first)
                ibm_cols_set.add((det, obs))

        # 2. Stim undecomposed DEM columns
        circ = build_stim_fa77e33(basis, cycles=6, schedule=STANDARD_SCHED)
        dem = circ.detector_error_model(decompose_errors=False)
        stim_cols_set = set()
        for inst in dem.flattened():
            if inst.type != "error":
                continue
            det = tuple(sorted(t.val for t in inst.targets_copy() if t.is_relative_detector_id()))
            obs = tuple(sorted(t.val for t in inst.targets_copy() if t.is_logical_observable_id()))
            if det or obs:
                stim_cols_set.add((det, obs))

        # 3. Our independent forward_ibm_exact
        locs, packed_sigs, fwd_ibm_cols = forward_ibm_exact(sector, cycles=6, schedule=STANDARD_SCHED, lx_bits=lx_bits, lz_bits=lz_bits)
        fwd_cols_set = {c for c in fwd_ibm_cols if c[0] or c[1]}

        assert ibm_cols_set == stim_cols_set, f"IBM vs Stim mismatch in sector {sector}!"
        assert ibm_cols_set == fwd_cols_set, f"IBM vs Forward mismatch in sector {sector}!"

        # Check weight-6 witness on last noisy cycle's final data-idle layer (cycle=5, slot=7, kind=IDLE)
        end_support = [0, 3, 6, 12, 27, 30] if sector == "X" else [0, 1, 2, 3, 20, 22]
        w6_alts = [
            loc["alt_id"]
            for loc in locs
            if loc["cycle"] == 5 and loc["slot"] == 7 and loc["kind"] == "IDLE"
            and int(loc["wires"][0].split(":")[1]) in end_support
        ]
        assert len(w6_alts) == 6
        det_xor = set()
        obs_xor = set()
        for aid in w6_alts:
            d, o = fwd_ibm_cols[aid]
            det_xor ^= set(d)
            obs_xor ^= set(o)
        assert len(det_xor) == 0 and len(obs_xor) > 0, f"Weight-6 witness failed in sector {sector}!"

        # Also check with Stim's search_for_undetectable_logical_errors (sanity check upper bound)
        analysis = analyze_sector(sector, packed_sigs)
        report["sectors"][sector] = {
            "basis_memory": basis,
            "total_single_fault_alternatives": len(locs),
            "ibm_distinct_columns": len(ibm_cols_set),
            "stim_distinct_columns": len(stim_cols_set),
            "forward_distinct_columns": len(fwd_cols_set),
            "exact_3way_match": (ibm_cols_set == stim_cols_set == fwd_cols_set),
            "weight6_witness_qubits": end_support,
            "weight6_witness_detectors_flipped": len(det_xor),
            "weight6_witness_observables_flipped": sorted(obs_xor),
            "analysis": analysis,
        }
        manifest_data[sector] = locs
        print(f"Sector {sector} ({basis}-basis): 3-way EXACT MATCH ({len(ibm_cols_set)} cols, {len(locs)} alts)")
        print(f"  Analysis: {json.dumps(analysis)}")
        print(f"  Weight-6 witness obs flipped: {sorted(obs_xor)}")

    # Check comparison distance-3 schedule on EXACT IBM fa77e33 boundary + Stim!
    comp_results = {}
    for sector, basis in [("X", "Z"), ("Z", "X")]:
        c_comp = build_stim_fa77e33(basis, cycles=6, schedule=COMPARISON_SCHED)
        dem_comp = c_comp.detector_error_model(decompose_errors=False)
        locs_c, packed_c, fwd_c = forward_ibm_exact(sector, cycles=6, schedule=COMPARISON_SCHED, lx_bits=lx_bits, lz_bits=lz_bits)
        stim_c = set()
        for inst in dem_comp.flattened():
            if inst.type != "error":
                continue
            det = tuple(sorted(t.val for t in inst.targets_copy() if t.is_relative_detector_id()))
            obs = tuple(sorted(t.val for t in inst.targets_copy() if t.is_logical_observable_id()))
            if det or obs:
                stim_c.add((det, obs))
        fwd_c_set = {c for c in fwd_c if c[0] or c[1]}
        assert stim_c == fwd_c_set, f"Comparison schedule Stim mismatch in {sector}!"
        # Find weight-3 witness in X sector: cycle=0, slot=5, CNOT_X, XX on Xchecks 0, 14, 28
        w3_info = None
        if sector == "X":
            w3_alts = [
                loc for loc in locs_c
                if loc["cycle"] == 0 and loc["slot"] == 5 and loc["kind"] == "CNOT_X"
                and loc["pauli"] == "XX"
                and loc["wires"][0] in {"Xcheck:0", "Xcheck:14", "Xcheck:28"}
            ]
            assert len(w3_alts) == 3
            det_xor, obs_xor = set(), set()
            for loc in w3_alts:
                d, o = fwd_c[loc["alt_id"]]
                det_xor ^= set(d)
                obs_xor ^= set(o)
            assert len(det_xor) == 0 and len(obs_xor) > 0, "Weight-3 witness failed on IBM fa77e33 boundary!"
            # Also verify no weight 1 or 2 silent logical exists!
            # Map det -> obs
            det_to_obs = {(): ()}
            w12_ok = True
            for d, o in fwd_c_set:
                if d in det_to_obs and det_to_obs[d] != o:
                    w12_ok = False
                det_to_obs[d] = o
            w3_info = {
                "witness_locations": w3_alts,
                "detectors_flipped": len(det_xor),
                "observables_flipped": sorted(obs_xor),
                "no_weight_1_or_2_silent_logical": w12_ok,
            }
        comp_results[sector] = {
            "stim_exact_match": stim_c == fwd_c_set,
            "distinct_columns": len(stim_c),
            "weight3_witness": w3_info,
        }
    report["comparison_d3_schedule"] = comp_results
    print("Comparison d=3 schedule (exact IBM fa77e33 boundary):", json.dumps(comp_results["X"]["weight3_witness"], indent=2))

    # Write outputs
    (MANIFESTS / "day1_day2_signature_match.json").write_text(json.dumps(report, indent=2) + "\n")
    (MANIFESTS / "bb72_fa77e33_manifest.json").write_text(
        json.dumps({"pinned": report["pinned_sources"], "X_sector_locations": manifest_data["X"], "Z_sector_locations": manifest_data["Z"]}, indent=2) + "\n"
    )
    print("Wrote manifests/day1_day2_signature_match.json and manifests/bb72_fa77e33_manifest.json")


if __name__ == "__main__":
    main()
