# 15-Minute Skeptical Referee Audit Checklist (`release_minmod9_v2.1`)

This checklist lets an independent referee verify every claim in `paper/paper_minmod9.tex` without trusting the authors, any AI assistant, floating-point rounding, Python `assert` statements, or C++ debug assertions.

## 1. Archive Integrity (30 sec)
```bash
sha256sum -c SHA256SUMS
```
Expect every line to report `OK` and exit code `0`.

## 2. Static Safety Checks (30 sec)
Confirm zero `assert` statements in Python verifiers (so `python3 -I -O` cannot strip checks), zero `<cassert>` / `assert(` in C++, and zero `sorry` / `admit` / `native_decide` / `Float` in Lean 4 (both proof library and `VerifyCert.lean`):
```bash
grep -nE "\bassert\s*\(|^\s*assert\s+" code/*.py code/*.cpp   # expect no hits
grep -n "cassert" code/*.cpp                                   # expect no hits
python3 -I -c 'import glob,re,sys; hits=[f"{p}:{m.group(1)}" for p in sorted(glob.glob("lean_minmod9/MinMod9/*.lean")+["lean_minmod9/VerifyCert.lean"]) for m in re.finditer(r"\b(sorry|admit|native_decide|Float)\b", re.sub(r"--[^\n]*","",re.sub(r"/-.*?-/", "", open(p).read(), flags=re.S)))]; sys.exit(bool(hits) and print("\n".join(hits)) or 0)'
```

## 3. Read & Run the Minimal Textbook Auditor (`audit_cert_minimal.py`) (5 min)
Inspect `code/audit_cert_minimal.py` (zero `float`, zero `math`, zero `assert`, direct translation of Sections 4–6 of `paper/paper_minmod9.tex` including the mass-conservation discount `mult_lp`, `mult_L7`, `mult_L5`). Run it under isolated, optimized Python (`-I -O`):
```bash
python3 -I -O code/audit_cert_minimal.py --cert-dir certs_r2 --workers 4 \
  NC1_m9_30k NC2_m7_15out T1_15out T2a_81o T_21_35 T_11_13_27a \
  T_27_11a T_11_13_63 T_21_17_49 T_21_19_63 T3_gen_m9
```
These 11 certificates cover **all 5 kinds (`0, 1, 2, 3, 4`)**, all 4 groups (`T1, T2, T3, NC`), both `is_drop49` branches (`42/41` and `294/293`), both `kind = 3` `drop21` branches, both negative controls, and every new theorem family. Expect `AUDIT=... CPP=... (EXACT, diff=0)` on every line, `PASS (<1)` for `T1`/`T2`, `RECORD` for `T3`, and `OK (>1)` for `NC1`/`NC2`.

## 4. Run the Fast Independent Python Verifier on All 35 Certs (3–5 min batches)
```bash
python3 -I -O code/verify_r2_exact.py --cert-dir certs_r2 --workers 4
```
Expect all **35/35** certificates to report `(EXACT)` (`diff == 0`), `T1`/`T2` strictly `< 1`, `T3` at `1.069936` (`100k`), `1.067176` (`200k`), and `1.065988` (`350k`), and `NC1`/`NC2` strictly `> 1`.

## 5. Recompile & Bit-for-Bit Diff the C++ Generator Under `-DNDEBUG` (1 min)
```bash
g++ -O3 -DNDEBUG -std=c++17 -fopenmp -o /tmp/cert_r2_exact_ndebug code/cert_r2_exact.cpp
/tmp/cert_r2_exact_ndebug --cert-dir /tmp/test_cpp_out \
  T1_15out T2a_81o T_21_35 T_21_49_63 T_11_13_27a T_27_11a T_11_13_63 NC1_m9_30k NC2_m7_15out
for f in T1_15out T2a_81o T_21_35 T_21_49_63 T_11_13_27a T_27_11a T_11_13_63 NC1_m9_30k NC2_m7_15out; do
  diff -q /tmp/test_cpp_out/$f.cert certs_r2/$f.cert && echo "BIT-IDENTICAL: $f"
done
rm -rf /tmp/test_cpp_out /tmp/cert_r2_exact_ndebug
```

## 6. Lean 4 Kernel, Axiom Audit, & Engine 4 Native Lean 4 Verifier (Lean 4 `v4.37.1`)

### 6a. Proof Library & 116-Declaration Axiom Audit
Inspect `lean_minmod9/MinMod9/FixedPointCore.lean` (7 zero-Mathlib shared primitives), `lean_minmod9/MinMod9/FixedPointSoundness.lean` (proves those exact primitives rationally sound), `lean_minmod9/MinMod9/R2Operator.lean`, and `lean_minmod9/MinMod9/Main.lean`. Then:
```bash
cd lean_minmod9
lake build MinMod9
lake env lean MinMod9/CheckAxioms.lean
```
Verify **all 116 declarations**: `MinMod9.rosser_threshold_check` depends on zero axioms, and the remaining 115 depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

### 6b. Engine 4: Zero-Mathlib Native Lean 4 Certificate Checker (`lake exe verify_cert`)
`VerifyCert.lean` imports `MinMod9.FixedPointCore` directly (zero `Mathlib` runtime dependency, compiles in ~13 seconds!) and executes the exact same integer primitives proved sound in `FixedPointSoundness.lean`:
```bash
lake build verify_cert
.lake/build/bin/verify_cert --cert-dir ../certs_r2 NC1_m9_30k NC2_m7_15out T1_15out T_27_11a
# Or omit IDs to verify all 35/35 certificates:
.lake/build/bin/verify_cert --cert-dir ../certs_r2
```
Expect `LEAN=... CPP=... (EXACT, diff=0)` on every certificate and `LEAN VERIFIER PASSED`.

## 7. External Dependency Check (1 min)
The only classical external theorem used outside the Lean 4 kernel (besides finite DP certificate execution verified in Steps 3–6b) is **Rosser (1939)**: $p_n > n \ln n$ for all $n \ge 1$. Combined with the kernel-checked zero-axiom inequality `9999991 > 13 * 664579`, this implies $p_n > 13n$ for all $n > \pi(10^7) = 664{,}579$.

## 8. Disclosed Negative Results & Barriers
Confirm transparency in `paper/paper_minmod9.tex` Remark 5.1 and Section 8:
- Unsound pointwise discount `1 - V(h)` explicitly refuted by 2-state anti-correlation counterexample (`0.60 > 0.50`, or `3.0 > 2.6`) and replaced by the unconditionally sound constant `max(0, 1 - V_{t+1}(1))`.
- Near-miss candidates omitted from theorem claims: `T_11_13_29` (`1.002234` at `350k`), `T_11_13_49` (`1.005049` with `d7=4/21` and `1.011135` with `d7=4/147` at `100k`), `T_27_13b_r1` (`1.006788` at `350k`), `T_27_45a`/`b` (`0.997762` / `1.010183` at `100k`), and `T_27_25a`/`b` (`0.997533` @ `100k` / `1.006877` @ `250k`).
