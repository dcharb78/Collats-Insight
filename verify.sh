#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"

echo "=== 1. LEAN 4 PURE-INIT HYGIENE & COMPILATION (5 MODULES, 15 THEOREMS) ==="
python3 - <<'PY'
import pathlib, re
files = sorted(pathlib.Path("lean").glob("*.lean"))
assert len(files) == 5, f"Expected 5 Lean files, found {len(files)}"
for p in files:
    txt = p.read_text(encoding="utf-8")
    clean = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    clean = re.sub(r"--.*", "", clean)
    for bad in (r"\bimport\b", r"\bMathlib\b", r"\bStd\b", r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bClassical\.choice\b", r"\btrustCompiler\b"):
        if re.search(bad, clean):
            raise SystemExit(f"FORBIDDEN TOKEN {bad} IN {p}")
print(f"LEAN_HYGIENE_OK ({len(files)} files)")
PY

THEOREM_COUNT=0
for f in lean/*.lean; do
  echo "--- Lean: $f ---"
  out="$("$LEAN_BIN" -DwarningAsError=true "$f")"
  echo "$out"
  if echo "$out" | grep -qE "Classical\.choice|sorryAx|ofReduceBool|trustCompiler"; then
    echo "FORBIDDEN AXIOM IN $f"
    exit 1
  fi
  cnt="$(echo "$out" | grep -Ec "depends on axioms:|does not depend on any axioms" || true)"
  THEOREM_COUNT=$((THEOREM_COUNT + cnt))
done
if [ "$THEOREM_COUNT" -ne 15 ]; then
  echo "EXPECTED 15 AXIOM-VERIFIED THEOREMS, GOT $THEOREM_COUNT"
  exit 1
fi
echo "LEAN_THEOREM_COUNT_OK ($THEOREM_COUNT/15)"

echo "=== 2. PYTHON AST-PURITY CHECK (FLOATS=0, TRUE_DIVS=0, RAND=0) ==="
python3 - <<'PY'
import ast, pathlib
for p in sorted(pathlib.Path("scripts").glob("*.py")):
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    fl = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value).__name__ == "float")
    dv = sum(1 for n in ast.walk(tree) if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div))
    rn = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.Import) and any("random" in a.name or "secrets" in a.name or a.name == "math" for a in n.names):
            rn += 1
        elif isinstance(n, ast.ImportFrom) and n.module and ("random" in n.module or "secrets" in n.module or n.module == "math"):
            rn += 1
    if fl or dv or rn:
        raise SystemExit(f"AST PURITY FAILED {p}: FLOATS={fl} TRUE_DIVS={dv} RAND_OR_MATH={rn}")
    print(f"AST_OK {p.name}: FLOATS=0 TRUE_DIVS=0 RAND_OR_MATH=0")
PY

echo "=== 3. PYTHON 2x DETERMINISTIC REPLAY CHECK ==="
for s in scripts/*.py; do
  echo "--- Running: $s ---"
  python3 "$s"
done
H1="$(shasum -a 256 results/*.json)"
for s in scripts/*.py; do
  python3 "$s" > /dev/null
done
H2="$(shasum -a 256 results/*.json)"
if [ "$H1" != "$H2" ]; then
  echo "REPLAY MISMATCH"
  exit 1
fi
echo "REPLAY_2X_SHA256_OK"

echo "ALL_CHECKS_PASSED"
