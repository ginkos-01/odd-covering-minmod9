#!/usr/bin/env bash
set -euo pipefail

MODE="${1:---quick}"
if [[ "$MODE" != "--quick" && "$MODE" != "--full" ]]; then
  echo "Usage: $0 [--quick | --full]"
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

TMPDIR_WORK="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

echo "=== [1/5] SHA-256 integrity check ==="
if [[ -f SHA256SUMS ]]; then
  sha256sum -c SHA256SUMS > /dev/null
  echo "  SHA256SUMS: ALL OK"
else
  echo "  (SHA256SUMS not present yet; skipping)"
fi

echo "=== [2/5] Static hardening checks (zero assert / cassert / sorry / admit / native_decide) ==="
if grep -nE "\bassert\s*\(|^\s*assert\s+" code/*.py code/*.cpp; then
  echo "FAIL: found assert statement"
  exit 1
fi
if grep -n "cassert" code/*.cpp; then
  echo "FAIL: found #include <cassert>"
  exit 1
fi
python3 -I - <<'PY'
import glob, re, sys
hits = []
for path in sorted(glob.glob("lean_minmod9/MinMod9/*.lean") + ["lean_minmod9/VerifyCert.lean"]):
    txt = open(path, "r", encoding="utf-8").read()
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    for m in re.finditer(r"\b(sorry|admit|native_decide|Float)\b", txt):
        hits.append(f"{path}: {m.group(1)}")
if hits:
    print("\n".join(hits))
    sys.exit(1)
PY
echo "  Static checks: PASS (0 hits)"

if [[ "$MODE" == "--quick" ]]; then
  CPP_CERTS=(NC1_m9_30k T1_15out T_27_11a)
  AUDIT_CERTS=(NC1_m9_30k NC2_m7_15out T1_15out T_27_11a)
  PY_CERTS=(NC1_m9_30k NC2_m7_15out T1_15out T_27_11a)
else
  CPP_CERTS=(T1_15out T2a_81o T_21_35 T_21_49_63 T_11_13_27a T_27_11a T_11_13_63 NC1_m9_30k NC2_m7_15out)
  AUDIT_CERTS=(NC1_m9_30k NC2_m7_15out T1_15out T2a_81o T_21_35 T_11_13_27a T_27_11a T_11_13_63 T_21_17_49 T_21_19_63 T3_gen_m9)
  PY_CERTS=()
fi

echo "=== [3/5] Compile & bit-for-bit diff C++ (-O3 -DNDEBUG) ==="
g++ -O3 -DNDEBUG -std=c++17 -fopenmp -o "$TMPDIR_WORK/cert_r2_exact" code/cert_r2_exact.cpp
"$TMPDIR_WORK/cert_r2_exact" --cert-dir "$TMPDIR_WORK/cpp_out" "${CPP_CERTS[@]}"
for f in "${CPP_CERTS[@]}"; do
  diff -q "$TMPDIR_WORK/cpp_out/$f.cert" "certs_r2/$f.cert"
  echo "  DIFF OK: $f"
done

echo "=== [4/5] Minimal textbook auditor (python3 -I -O) ==="
python3 -I -O code/audit_cert_minimal.py --cert-dir certs_r2 --workers 4 "${AUDIT_CERTS[@]}"

echo "=== [5/5] Fast independent Python verifier (python3 -I -O) ==="
if [[ ${#PY_CERTS[@]} -eq 0 ]]; then
  python3 -I -O code/verify_r2_exact.py --cert-dir certs_r2 --workers 4
else
  python3 -I -O code/verify_r2_exact.py --cert-dir certs_r2 --workers 4 "${PY_CERTS[@]}"
fi

echo ""
echo "=== REPRODUCE_ALL ($MODE) PASSED ==="
