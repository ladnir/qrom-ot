#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
case "${1:-all}" in
  all|batch)
    cd "$root/lean"
    lake build Checks
    lake env lean -DwarningAsError=true Verify.lean
    exit 0
    ;;
  echo)
    cd "$root/research/echo"
    lake build EchoOT.InteractivePacked
    ;;
  *)
    echo "usage: bash tools/check-lean.sh [all|batch|echo]" >&2
    exit 2
    ;;
esac

# The historical echo driver prints the theorem's axiom list.
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean -DwarningAsError=true Check.lean | tee "$report"
python3 - "$report" <<'PY'
import pathlib, re, sys
source = pathlib.Path("Check.lean").read_text()
expected = set(re.findall(r"^#print axioms (\S+)", source, re.M))
report = pathlib.Path(sys.argv[1]).read_text()
results = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem in expected:
    if theorem not in results:
        raise SystemExit(f"missing axiom report for {theorem}")
    axioms = {name.strip() for name in results[theorem].split(",") if name.strip()}
    if axioms - allowed:
        raise SystemExit(f"unexpected axioms in {theorem}: {axioms - allowed}")
print(f"Checked the axiom dependencies of {len(expected)} theorem(s).")
PY
