#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"

echo "[1/4] Checking for forbidden keywords (sorry, admit, axiom) in Lean sources..."
if grep -rnE '\b(sorry|admit)\b|^\s*axiom\b' "$LEAN_DIR/TraceMonomialMC" "$LEAN_DIR/TraceMonomialMC.lean"; then
  echo "ERROR: Found sorry, admit, or custom axiom declaration."
  exit 1
fi
echo "OK: 0 sorry, 0 admit, 0 custom axioms."

echo "[2/4] Building TraceMonomialMC..."
(cd "$LEAN_DIR" && lake build TraceMonomialMC)

echo "[3/4] Auditing axioms for all 19 main theorems..."
AXIOM_OUT="$(cd "$LEAN_DIR" && lake env lean VerifyAxioms.lean 2>&1)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PY'
import re
import sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
if len(entries) != 19:
    print(f"ERROR: Expected 19 axiom entries, got {len(entries)}.")
    sys.exit(1)

for name, ax_str in entries:
    axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
    extra = axioms - allowed
    if extra:
        print(f"ERROR: {name} uses disallowed axioms: {sorted(extra)}")
        sys.exit(1)

print(f"OK: All {len(entries)} theorems depend strictly on {sorted(allowed)}.")
PY

echo "[4/4] Checking compiled paper PDF..."
if [[ -f "$ROOT_DIR/paper/main.pdf" ]]; then
  echo "OK: paper/main.pdf present ($(wc -c < "$ROOT_DIR/paper/main.pdf" | tr -d ' ') bytes)."
else
  echo "WARNING: paper/main.pdf not found."
fi
