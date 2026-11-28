"""Export exact pinned `.stim` circuit files for IBM fa77e33 BB72 (Z-memory & X-memory)
and valid comparison schedules, and verify 100% Stim DEM match against IBM decoder_setup.py.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
import stim

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import day1_day2_audit as A

MANIFESTS = ROOT / "manifests"


def build_bb72_stim(sched: tuple[list, list], basis: str, cycles: int = 6, p: float = 1e-3) -> stim.Circuit:
    """Exact Stim circuit matching IBM sbravyi/BivariateBicycleCodes@fa77e33/decoder_setup.py
    and tropidist papers/bravyi_repo_circuit.py verbatim.
    Qubit layout:
      0..71   : data qubits (0..35 left block L, 36..71 right block R)
      72..107 : Z-check ancillas (za[j] = 72 + j)
      108..143: X-check ancillas (xa[j] = 108 + j)
    """
    assert basis in ("Z", "X")
    sX, sZ = sched
    lx, lz = A.css_logicals(A.HX_MASKS, A.HZ_MASKS, 72)
    data = list(range(72))
    za = list(range(72, 108))
    xa = list(range(108, 144))

    c = stim.Circuit()
    c.append("R" if basis == "Z" else "RX", data)
    c.append("R", za)
    c.append("TICK")

    def cnot(pairs: list[tuple[int, int]], noisy: bool):
        flat = [v for pair in pairs for v in pair]
        c.append("CX", flat)
        if noisy:
            c.append("DEPOLARIZE2", flat, p)

    def idle(qubits: list[int], noisy: bool):
        if noisy and qubits:
            c.append("DEPOLARIZE1", qubits, p)

    def add_detectors(r: int, kind: str):
        for j in range(36):
            cur = stim.target_rec(-36 + j)
            targets = [cur] if r == 0 else [cur, stim.target_rec(-108 + j)]
            c.append("DETECTOR", targets, (j, 0, r, 3 if kind == "Z" else 0))

    for cyc in range(cycles + 2):
        noisy = cyc < cycles
        # Slot 0: PrepX on xa, CNOT_Z for sZ[0], IDLE on unused data
        c.append("RX", xa)
        if noisy:
            c.append("Z_ERROR", xa, p)
        d0 = sZ[0]
        if d0 is not None:
            pairs0 = [(A.ZS[j][d0], za[j]) for j in range(36)]
            cnot(pairs0, noisy)
            busy0 = {A.ZS[j][d0] for j in range(36)}
        else:
            busy0 = set()
        idle([q for q in data if q not in busy0], noisy)
        c.append("TICK")

        # Slots 1..5: CNOT_X for sX[t], CNOT_Z for sZ[t]
        for t in range(1, 6):
            dx, dz = sX[t], sZ[t]
            if dx is not None:
                cnot([(xa[j], A.XS[j][dx]) for j in range(36)], noisy)
            if dz is not None:
                cnot([(A.ZS[j][dz], za[j]) for j in range(36)], noisy)
            c.append("TICK")

        # Slot 6: MeasZ on za, CNOT_X for sX[6], IDLE on unused data
        if noisy:
            c.append("X_ERROR", za, p)
        c.append("M", za)
        if basis == "Z":
            add_detectors(cyc, "Z")
        dx6 = sX[6]
        if dx6 is not None:
            cnot([(xa[j], A.XS[j][dx6]) for j in range(36)], noisy)
            busy6 = {A.XS[j][dx6] for j in range(36)}
        else:
            busy6 = set()
        idle([q for q in data if q not in busy6], noisy)
        c.append("TICK")

        # Slot 7: IDLE on all data, MeasX on xa, PrepZ on za
        idle(data, noisy)
        if noisy:
            c.append("Z_ERROR", xa, p)
        c.append("MX", xa)
        if basis == "X":
            add_detectors(cyc, "X")
        c.append("R", za)
        if noisy:
            c.append("X_ERROR", za, p)
        c.append("TICK")

    # Terminal noiseless data readout + logical observables
    c.append("M" if basis == "Z" else "MX", data)
    logs = lz if basis == "Z" else lx
    for a, mask in enumerate(logs):
        c.append("OBSERVABLE_INCLUDE", [stim.target_rec(-72 + q) for q in A.bits(mask)], a)

    # Confirm deterministic detectors via Stim
    c.detector_error_model(decompose_errors=False)
    return c


def dem_columns(c: stim.Circuit) -> set[tuple[tuple[int, ...], tuple[int, ...]]]:
    dem = c.detector_error_model(decompose_errors=False)
    cols = set()
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        det = tuple(sorted(t.val for t in inst.targets_copy() if t.is_relative_detector_id()))
        obs = tuple(sorted(t.val for t in inst.targets_copy() if t.is_logical_observable_id()))
        if det or obs:
            cols.add((det, obs))
    return cols


def main():
    ns, lx, lz = A.run_ibm_decoder_setup(6)
    ibm_cols = {}
    for basis, table, first in (("Z", ns["HXdict"], ns["first_logical_rowX"]),
                                ("X", ns["HZdict"], ns["first_logical_rowZ"])):
        cols = set()
        for supp in table:
            if supp:
                det = tuple(s for s in supp if s < first)
                obs = tuple(s - first for s in supp if s >= first)
                cols.add((det, obs))
        ibm_cols[basis] = cols

    exports = [
        ("bb72_fa77e33_r6_z.stim", A.STANDARD_SCHED, "Z", 6),
        ("bb72_fa77e33_r6_x.stim", A.STANDARD_SCHED, "X", 6),
        ("bb72_comparison_d3_r6_z.stim", A.COMPARISON_SCHED, "Z", 6),
    ]
    hashes = {}
    for fname, sched, basis, cyc in exports:
        c = build_bb72_stim(sched, basis, cyc)
        text = str(c) + "\n"
        out = MANIFESTS / fname
        out.write_text(text)
        # Re-read via stim.Circuit.from_file to verify round-trip
        c2 = stim.Circuit.from_file(str(out))
        cols = dem_columns(c2)
        if sched == A.STANDARD_SCHED and cyc == 6:
            assert cols == ibm_cols[basis], f"DEM mismatch vs IBM fa77e33 for {fname}!"
        sha = hashlib.sha256(out.read_bytes()).hexdigest()
        hashes[fname] = {
            "bytes": len(text.encode()),
            "lines": len(text.splitlines()),
            "dem_nonzero_cols": len(cols),
            "sha256": sha,
        }
        print(f"Wrote {out.name}: {len(text.encode()):,} bytes, {len(text.splitlines())} lines, {len(cols)} DEM cols, sha256={sha[:16]}...")

    (MANIFESTS / "pinned_stim_hashes.json").write_text(json.dumps(hashes, indent=2) + "\n")

    # Emit BB72CircuitDistance/PinnedStim.lean with verbatim per-line string literals
    # chunked into <=80-line blocks for fast O(N) Lean elaboration and O(1) kernel stack depth.
    lean_blocks = [
        "/-",
        "Copyright (c) 2026 Dale Richards-Smith, RS9 Systems.",
        "Verbatim line-by-line pinned `.stim` circuit files emitted by `scripts/export_pinned_stim.py`.",
        "Verified byte-for-byte against `manifests/*.stim` SHA-256 hashes in `scripts/ci_audit.sh`.",
        "-/",
        "namespace BB72CircuitDistance",
        "",
    ]
    lean_names = [
        ("bb72_fa77e33_r6_z.stim", "pinnedStimR6ZLines"),
        ("bb72_fa77e33_r6_x.stim", "pinnedStimR6XLines"),
        ("bb72_comparison_d3_r6_z.stim", "pinnedStimCompD3ZLines"),
    ]
    for fname, defname in lean_names:
        raw_lines = (MANIFESTS / fname).read_text().splitlines()
        sha = hashes[fname]["sha256"]
        lean_blocks.append(f"/-- Verbatim `{fname}` ({len(raw_lines)} lines, SHA-256 `{sha}`). -/")
        chunk_refs = []
        chunk_size = 75
        for ci in range(0, len(raw_lines), chunk_size):
            cname = f"{defname}_c{ci // chunk_size}"
            chunk = raw_lines[ci : ci + chunk_size]
            lits = ",\n  ".join(json.dumps(l) for l in chunk)
            lean_blocks.append(f"private def {cname} : List String := [\n  {lits}\n]")
            chunk_refs.append(cname)
        lean_blocks.append(f"def {defname} : List String :=\n  " + " ++ ".join(chunk_refs))
        lean_blocks.append("")
    lean_blocks.append("end BB72CircuitDistance")
    out_lean = ROOT / "BB72CircuitDistance" / "PinnedStim.lean"
    out_lean.write_text("\n".join(lean_blocks) + "\n")
    print(f"Wrote {out_lean} ({out_lean.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
