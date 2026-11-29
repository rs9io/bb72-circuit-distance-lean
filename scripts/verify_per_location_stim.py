#!/usr/bin/env python3
import json
import subprocess
from pathlib import Path

import numpy as np
import stim

ROOT = Path(__file__).resolve().parent.parent

CASES = [
    ("bb72_fa77e33_r6_z", "manifests/bb72_fa77e33_r6_z.stim", "Sector.X", "X"),
    ("bb72_fa77e33_r6_x", "manifests/bb72_fa77e33_r6_x.stim", "Sector.Z", "Z"),
    ("bb72_comparison_d3_r6_z", "manifests/bb72_comparison_d3_r6_z.stim", "Sector.X", "X"),
]

LEAN_DUMP = r"""
import BB72CircuitDistance
open BB72CircuitDistance

private def packDetObs (rawAndObs : Nat) : Nat :=
  sparsifyDet (rawAndObs &&& ((1 <<< 288) - 1)) ||| ((rawAndObs >>> 288) <<< 288)

private def dumpOrdered (sec : Sector) (lines : List String) : IO Unit := do
  let some ops := parseAndCompileStimLines sec 6 lines
    | throw (IO.userError "parseAndCompileStimLines failed")
  let rec go (revOps : List Op) (sAfter : Vec144 Nat) (acc : List Nat) : List Nat :=
    match revOps with
    | [] => acc
    | op :: rest =>
      let sBefore := stepBwd sec op sAfter
      let sSite := if opFaultBefore op then sBefore else sAfter
      let alts : List Nat := match op, sec with
        | .cnot c t true, _ => [1 <<< c, 1 <<< t, (1 <<< c) ||| (1 <<< t)]
        | .idle q true, _ => [1 <<< q]
        | .prepZ j true, .X | .measZ j _ true, .X => [1 <<< (72 + j)]
        | .prepX j true, .Z | .measX j _ true, .Z => [1 <<< (108 + j)]
        | _, _ => []
      go rest sBefore (alts.map (fun m => packDetObs (evalSens sSite m)) ++ acc)
  for s in go ops.reverse (initSensR 288 sec) [] do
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
    lean_sigs = [int(line) for line in proc.stdout.splitlines() if line.strip()]
    assert len(lean_sigs) == len(CASES) * 9072, f"Expected {len(CASES) * 9072}, got {len(lean_sigs)}"

    results = []
    for idx, (label, rel_path, sec_name, pauli) in enumerate(CASES):
        sim = stim.FlipSimulator(batch_size=9072, disable_stabilizer_randomization=True)
        j = 0
        for inst in stim.Circuit.from_file(str(ROOT / rel_path)):
            if inst.name not in ("DEPOLARIZE1", "DEPOLARIZE2", "X_ERROR", "Z_ERROR"):
                sim.do(inst)
                continue
            if inst.name in ("X_ERROR", "Z_ERROR") and inst.name[0] != pauli:
                continue
            wires = [t.value for t in inst.targets_copy()]
            mask = np.zeros((144, 9072), dtype=bool)
            if inst.name == "DEPOLARIZE2":
                for c, t in zip(wires[::2], wires[1::2]):
                    mask[c, j] = mask[t, j + 1] = mask[c, j + 2] = mask[t, j + 2] = True
                    j += 3
            else:
                for q in wires:
                    mask[q, j] = True
                    j += 1
            sim.broadcast_pauli_errors(pauli=pauli, mask=mask)
        assert j == 9072

        packed = np.packbits(
            np.concatenate((sim.get_detector_flips(), sim.get_observable_flips()), axis=0).T,
            axis=1,
            bitorder="little",
        )
        lean_slice = lean_sigs[idx * 9072 : (idx + 1) * 9072]
        mism = [k for k, row in enumerate(packed) if int.from_bytes(row.tobytes(), "little") != lean_slice[k]]
        assert not mism, f"{label}: {len(mism)} mismatches (first: {mism[:5]})"
        results.append(
            {
                "label": label,
                "stim_file": rel_path,
                "sector": sec_name,
                "pauli": pauli,
                "alternatives_checked": j,
                "mismatches": 0,
            }
        )
        print(f"PASS {label}: {j} checked, mismatches=0")

    out_path = ROOT / "manifests" / "per_location_stim_match.json"
    out_path.write_text(
        json.dumps(
            {
                "script": "scripts/verify_per_location_stim.py",
                "stim_version": stim.__version__,
                "total_alternatives_checked": sum(r["alternatives_checked"] for r in results),
                "total_mismatches": 0,
                "cases": results,
            },
            indent=2,
        )
        + "\n"
    )


if __name__ == "__main__":
    main()
