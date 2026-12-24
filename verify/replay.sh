#!/usr/bin/env bash
# Deterministic one-command replay for Brendle-Lacaze-Masmonteil-Ueckerdt Q7.3.
# Exits 0 iff the exact Python verifier and the standalone Lean 4 audit pass.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if ! command -v lean >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lean" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "[replay] Exact Python verification suite"
python3 -B verify/verify_brendle.py > "$TMP/verify.log"
tail -n 4 "$TMP/verify.log"

echo "[replay] Standalone Lean 4.37.1 strict audit (0 warnings, 0 sorry/custom axioms)"
if ! command -v lean >/dev/null 2>&1; then
  echo "ERROR: lean not found on PATH" >&2
  exit 1
fi
lean --version
python3 -B verify/audit_lean.py lean/BrendleDenseRatios.lean \
  --strict-warnings --require-autoimplicit-false > "$TMP/audit.json"
python3 - "$TMP/audit.json" <<'PY'
import json, sys
res = json.load(open(sys.argv[1]))
print(
    f"[replay] audit verdict={res['verdict']} theorems={res['theorems_checked']} "
    f"warnings={res['compiler_warnings_count']} "
    f"uninhabited_structures={res['uninhabited_structures']}"
)
if (
    res["verdict"] != "PASS"
    or res["compiler_warnings_count"] != 0
    or res["errors"]
    or res["uninhabited_structures"]
):
    print(json.dumps(res, indent=2))
    sys.exit(1)
PY

echo "[replay] ALL CHECKS PASSED"
