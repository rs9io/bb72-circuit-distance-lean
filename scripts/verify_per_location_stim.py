#!/usr/bin/env python3
"""Independent per-location, per-sector Stim 1.16.0 vs Lean 4 forward-semantics audit.

For each of the three pinned R=6 `.stim` exports:
  - manifests/bb72_fa77e33_r6_z.stim (Z-memory / Sector.X, 9,072 alternatives)
  - manifests/bb72_fa77e33_r6_x.stim (X-memory / Sector.Z, 9,072 alternatives)
  - manifests/bb72_comparison_d3_r6_z.stim (d=3 comparison / Sector.X, 9,072 alternatives)

Evaluates all 27,216 ordered single-location fault signatures directly inside Lean 4
(`parseAndCompileStimLines` -> `bwdSens`) and compares each one bit-for-bit against
physical Pauli fault injection in `stim.FlipSimulator.broadcast_pauli_errors`.
Writes `manifests/per_location_stim_match.json`.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import numpy as np
import stim

ROOT = Path(__file__).resolve().parent.parent

CASES = [
    ("bb72_fa77e33_r6_z", "manifests/bb72_fa77e33_r6_z.stim", "Sector.X", "pinnedStimR6ZLines", "X"),
    ("bb72_fa77e33_r6_x", "manifests/bb72_fa77e33_r6_x.stim", "Sector.Z", "pinnedStimR6XLines", "Z"),
    ("bb72_comparison_d3_r6_z", "manifests/bb72_comparison_d3_r6_z.stim", "Sector.X", "pinnedStimCompD3ZLines", "X"),
]

LEAN_DUMP = r"""
import BB72CircuitDistance
open BB72CircuitDistance

private def packDetObs (rawAndObs : Nat) : Nat :=
  let raw := rawAndObs &&& ((1 <<< 288) - 1)
  let obs := rawAndObs >>> 288
  sparsifyDet raw ||| (obs <<< 288)

private def dumpOrdered (sec : Sector) (lines : List String) : IO Unit := do
  let some ops := parseAndCompileStimLines sec 6 lines
    | throw (IO.userError "parseAndCompileStimLines failed")
  -- Call Lean's actual verified backward adjoint (Circuit.initSensR / stepBwd / opFaultBefore / evalSens)
  let rec go (revOps : List Op) (S_after : Vec144 Nat) (acc : List Nat) : List Nat :=
    match revOps with
    | [] => acc
    | op :: rest =>
      let S_before := stepBwd sec op S_after
      let S_site := if opFaultBefore op then S_before else S_after
      let alts : List Nat :=
        match op with
        | .cnot c t true => [1 <<< c, 1 <<< t, (1 <<< c) ||| (1 <<< t)]
        | .idle q true => [1 <<< q]
        | .prepZ j true => match sec with | .X => [1 <<< (72 + j)] | .Z => []
        | .prepX j true => match sec with | .Z => [1 <<< (108 + j)] | .X => []
        | .measZ j _ true => match sec with | .X => [1 <<< (72 + j)] | .Z => []
        | .measX j _ true => match sec with | .Z => [1 <<< (108 + j)] | .X => []
        | _ => []
      let sigs := alts.map (fun m => packDetObs (evalSens S_site m))
      go rest S_before (sigs ++ acc)
  let out := go ops.reverse (initSensR 288 sec) []
  for s in out do
    IO.println s

#eval do
  dumpOrdered Sector.X pinnedStimR6ZLines
  dumpOrdered Sector.Z pinnedStimR6XLines
  dumpOrdered Sector.X pinnedStimCompD3ZLines
"""


def main() -> None:
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=LEAN_DUMP,
        text=True,
        capture_output=True,
        cwd=ROOT,
        check=True,
    )
    lean_sigs = [int(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    expected_total = 3 * 9072
    assert len(lean_sigs) == expected_total, f"Expected {expected_total} Lean signatures, got {len(lean_sigs)}"

    results = []
    total_checked = 0
    total_mismatches = 0

    for idx, (label, rel_path, sec_name, _lean_const, pauli) in enumerate(CASES):
        circuit = stim.Circuit.from_file(str(ROOT / rel_path))
        sim = stim.FlipSimulator(batch_size=9072, disable_stabilizer_randomization=True)
        j = 0
        for inst in circuit:
            if inst.name not in ("DEPOLARIZE1", "DEPOLARIZE2", "X_ERROR", "Z_ERROR"):
                sim.do(inst)
                continue
            if inst.name in ("X_ERROR", "Z_ERROR") and inst.name[0] != pauli:
                continue
            wires = [t.value for t in inst.targets_copy()]
            mask = np.zeros((144, 9072), dtype=bool)
            if inst.name == "DEPOLARIZE2":
                for ctrl, tgt in zip(wires[::2], wires[1::2]):
                    mask[ctrl, j] = True
                    mask[tgt, j + 1] = True
                    mask[ctrl, j + 2] = True
                    mask[tgt, j + 2] = True
                    j += 3
            else:
                for q in wires:
                    mask[q, j] = True
                    j += 1
            sim.broadcast_pauli_errors(pauli=pauli, mask=mask)
        assert j == 9072, f"{label}: expected 9072 injected alternatives, got {j}"

        det_obs = np.concatenate((sim.get_detector_flips(), sim.get_observable_flips()), axis=0).T
        packed = np.packbits(det_obs, axis=1, bitorder="little")
        lean_slice = lean_sigs[idx * 9072 : (idx + 1) * 9072]
        mismatches = [
            k for k, row in enumerate(packed) if int.from_bytes(row.tobytes(), "little") != lean_slice[k]
        ]
        total_checked += j
        total_mismatches += len(mismatches)
        results.append(
            {
                "label": label,
                "stim_file": rel_path,
                "sector": sec_name,
                "pauli": pauli,
                "alternatives_checked": j,
                "mismatches": len(mismatches),
            }
        )
        print(f"PASS {label}: {j} per-location alternatives checked, mismatches={len(mismatches)}")
        assert not mismatches, f"{label}: found {len(mismatches)} mismatches (first: {mismatches[:5]})"

    out = {
        "script": "scripts/verify_per_location_stim.py",
        "stim_version": stim.__version__,
        "total_alternatives_checked": total_checked,
        "total_mismatches": total_mismatches,
        "cases": results,
    }
    out_path = ROOT / "manifests" / "per_location_stim_match.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"Wrote {out_path.relative_to(ROOT)} ({total_checked} checked, {total_mismatches} mismatches)")


if __name__ == "__main__":
    main()
