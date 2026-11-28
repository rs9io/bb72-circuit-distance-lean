#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Recursive source hygiene scan (zero sorry, admit, native_decide, external axiom in code) ==="
python3 - <<'PY'
import re, sys
from pathlib import Path

def strip_lean_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i:i+2] == "/-":
                depth = 1
                i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)

files = [Path("BB72CircuitDistance.lean")] + sorted(Path("BB72CircuitDistance").rglob("*.lean"))
if len(files) != 16:
    print(f"FAIL: Expected 16 Lean source files, found {len(files)}", file=sys.stderr)
    sys.exit(1)

bad = []
for f in files:
    code = strip_lean_comments(f.read_text(encoding="utf-8"))
    for lineno, line in enumerate(code.splitlines(), 1):
        if re.search(r"\b(sorry|admit|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler)\b", line):
            bad.append(f"{f}:{lineno}: {line.strip()}")
        if re.search(r"^\s*(private\s+|protected\s+)?axiom\b", line):
            bad.append(f"{f}:{lineno}: {line.strip()}")

if bad:
    print("FAIL: Forbidden token or axiom found in Lean code:", file=sys.stderr)
    for b in bad:
        print("  " + b, file=sys.stderr)
    sys.exit(1)
print(f"PASS: Recursively scanned {len(files)} Lean files (comments/strings stripped) — zero sorry, zero admit, zero native_decide, zero custom axioms.")
PY

echo "=== 2. Pinned .stim manifest SHA-256 verification (unconditional, immune to PYTHONOPTIMIZE) ==="
python3 - <<'PY'
import hashlib, json, sys
from pathlib import Path

root = Path(".")
hashes = json.loads((root / "manifests" / "pinned_stim_hashes.json").read_text(encoding="utf-8"))
expected_files = [
    "bb72_fa77e33_r6_z.stim",
    "bb72_fa77e33_r6_x.stim",
    "bb72_comparison_d3_r6_z.stim",
]
for fname in expected_files:
    raw = (root / "manifests" / fname).read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    expected_sha = hashes[fname]["sha256"]
    expected_bytes = hashes[fname]["bytes"]
    if actual_sha != expected_sha:
        print(f"FAIL: {fname} SHA-256 mismatch ({actual_sha} != {expected_sha})", file=sys.stderr)
        sys.exit(1)
    if len(raw) != expected_bytes:
        print(f"FAIL: {fname} byte-length mismatch ({len(raw)} != {expected_bytes})", file=sys.stderr)
        sys.exit(1)
    print(f"PASS: manifests/{fname} ({len(raw)} bytes, sha256={actual_sha[:16]}...)")
PY

echo "=== 3. Lean-native evaluated .stim byte check, complete 16-module axiom audit & headline type check ==="
lake env lean scripts/audit_axioms.lean

echo "=== 4. Standalone Lean 4.36.0 kernel replay (leanchecker) ==="
lake env leanchecker BB72CircuitDistance

echo "=== ALL PHASE 2 VERIFICATION GATES PASSED ==="
