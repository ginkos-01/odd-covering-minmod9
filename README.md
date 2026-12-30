# Odd Distinct Covering Systems with Minimum Modulus 9 — Audit & Release Package (`v2.1`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25802803.svg)](https://doi.org/10.5281/zenodo.25802803)

**Author:** KWOK Chun (郭鎮, Ginkos)

This self-contained, offline-reproducible archive packages the `v2.1` theorems (powered by the unconditionally sound **mass-conservation discount factor** $\max(0, 1 - V_{t+1}(1))$), formal Lean 4 soundness proofs (**116/116 standard-axiom declarations**), **35** zero-float outward-rounded certificates, **four independent exact zero-float verification engines** (including a zero-Mathlib compiled Lean 4 native executable `lake exe verify_cert` calling the exact shared integer primitives proved sound in Lean 4!), and the compiled 9-page publication-grade PDF preprint for finite odd distinct covering systems of $\mathbb{Z}$ with $\min \mathcal{D} = 9$ (Erdős–Selfridge conjecture, Erdős #7).

Every mathematical claim can be verified independently offline **without trusting any AI system or the authors**.

## Summary of Main Results

For any finite covering system $\mathcal{C} = \{a_d \pmod d : d \in \mathcal{D}\}$ of $\mathbb{Z}$ with distinct odd moduli $d > 1$ and $\min \mathcal{D} = 9$:

1. **Unconditional Forced Moduli:** $15 \in \mathcal{D}$ ($45 \mid \mathrm{lcm}(\mathcal{D})$), $21 \in \mathcal{D} \lor 27 \in \mathcal{D}$, $21 \in \mathcal{D} \lor 35 \in \mathcal{D}$ ($315 \mid \mathrm{lcm}(\mathcal{D})$), and **unconditionally $11 \in \mathcal{D} \lor 27 \in \mathcal{D}$** (`T_27_11a` `100k`, `T_27_11b_r1/r3` `350k`), forcing **$11 \in \mathcal{D} \lor 945 \mid \mathrm{lcm}(\mathcal{D})$**.
2. **Upgraded Unconditional Dichotomy at $\{11, 13\}$ (9 Forced Moduli):**
   $$11 \in \mathcal{D} \;\lor\; 13 \in \mathcal{D} \;\lor\; \{17, 19, 21, 23, 25, 27, 35, 45, 63\} \subseteq \mathcal{D}$$
   forcing unconditionally:
   $$3{,}465 \mid \mathrm{lcm}(\mathcal{D}) \;\lor\; 12{,}285 \mid \mathrm{lcm}(\mathcal{D}) \;\lor\; 35{,}102{,}025 \mid \mathrm{lcm}(\mathcal{D}).$$
3. **Upgraded Branch B Dichotomy ($21 \notin \mathcal{D}$):**
   $$21 \in \mathcal{D} \;\lor\; 218{,}243{,}025 \mid \mathrm{lcm}(\mathcal{D}) \;\lor\; 1{,}849{,}322{,}475 \mid \mathrm{lcm}(\mathcal{D}) \;\lor\; 2{,}066{,}889{,}825 \mid \mathrm{lcm}(\mathcal{D})$$
   and independently:
   $$21 \in \mathcal{D} \;\lor\; 63 \in \mathcal{D} \;\lor\; 1{,}527{,}701{,}175 \mid \mathrm{lcm}(\mathcal{D}).$$
4. **New Global $\min \mathcal{D} = 9$ Upper Bound Record:**
   - `100k`: $1{,}069{,}936{,}467{,}046 / 10^{12} \approx \mathbf{1.069936}$
   - `200k`: $1{,}067{,}176{,}296{,}619 / 10^{12} \approx \mathbf{1.067176}$
   - `350k`: $1{,}065{,}988{,}562{,}827 / 10^{12} \approx \mathbf{1.065988}$ ($-0.0207$ vs Xiang `1.0867`, $-0.0408$ vs Dai–Li–Li–Yi `1.1068`).
5. **Negative Controls:** `NC1_m9_30k` (`1.080783 > 1`) and `NC2_m7_15out` (`1.217704 > 1`).

## Directory Structure

```text
release_minmod9/
├── README.md                    # This file
├── AUDIT_CHECKLIST.md           # 15-minute skeptical referee audit guide
├── CITATION.cff                 # Machine-readable citation metadata (GitHub/Zenodo)
├── LICENSE                      # Dual license (MIT for code/Lean/certs, CC BY 4.0 for paper)
├── reproduce_all.sh             # One-command offline verification script
├── SHA256SUMS                   # Integrity manifest for all files in this archive
├── paper/
│   ├── paper_minmod9.tex        # Publication-grade LaTeX preprint (arXiv-ready)
│   └── paper_minmod9.pdf        # Compiled 9-page PDF preprint (visually verified)
├── certs_r2/                    # All 35 exact zero-float certificate files (.cert)
├── code/
│   ├── cert_r2_exact.cpp        # Engine 1: C++ generator/verifier (__int128 + 256-bit, zero <cassert>)
│   ├── verify_r2_exact.py       # Engine 2: Fast pure-Python int verifier (zero float, zero assert)
│   └── audit_cert_minimal.py    # Engine 3: Concise textbook single-file auditor (zero float, zero assert)
└── lean_minmod9/                # Clean Lean 4 v4.37.1 / Mathlib4 source (no .lake/)
    ├── lakefile.toml            # Library `MinMod9` + zero-Mathlib executable `verify_cert`
    ├── lake-manifest.json
    ├── lean-toolchain
    ├── MinMod9.lean             # Pure IO-free mathematical library root
    ├── VerifyCert.lean          # Engine 4: Native Lean 4 checker (zero Float, zero Mathlib runtime)
    └── MinMod9/
        ├── Defs.lean
        ├── ConvexOrder.lean
        ├── R2Operator.lean
        ├── Stage357.lean
        ├── FixedPointCore.lean       # 7 zero-Mathlib shared primitives executed by VerifyCert.lean
        ├── FixedPointSoundness.lean  # Proves all FixedPointCore primitives rationally sound
        ├── Main.lean                 # All v1.1 + v2.0 theorems & non-vacuity witnesses
        └── CheckAxioms.lean          # Audits all 116 exported declarations
```

## Quick Verification

```bash
# Quick check: SHA-256, static checks, C++ -DNDEBUG regen/diff, minimal auditor, Python -I -O
bash reproduce_all.sh --quick

# Full check (all 35 certs in Python -I -O + 11 representative certs in audit_cert_minimal.py)
bash reproduce_all.sh --full

# Engine 4: Zero-Mathlib compiled Lean 4 checker (requires Lean 4 v4.37.1)
cd lean_minmod9 && lake build verify_cert
.lake/build/bin/verify_cert --cert-dir ../certs_r2 NC1_m9_30k T1_15out
```

For the step-by-step skeptical referee protocol (including Lean 4 kernel & 116-declaration axiom verification), see `AUDIT_CHECKLIST.md`.

## Trust Boundary

| Layer | Scope | Verification | External Trust |
| --- | --- | --- | --- |
| 1. Formal Kernel | Analytical bounds, 2D ICX, convex-grid operator, mass-conservation discount, fixed-point integer soundness (`FixedPointCore` proved in `FixedPointSoundness`), mod-9 unit symmetry, all dichotomy/divisibility logic | Lean 4 `v4.37.1` / Mathlib4 (`116/116` decls: 1 zero-axiom, 115 on `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`) | Lean 4 kernel |
| 2. Finite DP Certs | All 35 `.cert` files ($p_{\max} \le 350\text{k}$) | **4 zero-float engines**: `-O3 -DNDEBUG` C++ (35/35), `verify_r2_exact.py -I -O` (35/35), `audit_cert_minimal.py -I -O` (11 representative), native Lean 4 `lake exe verify_cert` (35/35), all `diff == 0` | GCC, CPython, Lean 4 runtime, human inspection of `audit_cert_minimal.py` |
| 3. Analytic Tail | $p_n > 13n$ for $n > \pi(10^7) = 664{,}579$ | Rosser (1939) + Lean kernel zero-axiom check `9999991 > 13 * 664579` + tail-telescoping lemmas | Rosser (1939) |
| 4. Controls & Barriers | Negative controls strictly `> 1`; even coverings (`min D = 20, 4`) `>> 1`; disclosed near-misses (`T_11_13_29`, `T_11_13_49`, `T_27_13b_r1`, `T_27_45b`, `T_27_25b`) | Same pipeline | None |

## License & Provenance

- Code, Lean 4 formalization, and certificates: **MIT License** (`LICENSE`).
- Manuscript (`paper/paper_minmod9.tex` and `paper/paper_minmod9.pdf`): **CC BY 4.0**.
- Citation metadata: `CITATION.cff`.

AI coding and proof assistants were used during bound exploration, catching and resolving the anti-correlation hazard (Remark 5.1 in the preprint), implementation hardening, Lean 4 formalization, and manuscript editing. No theorem depends on trusting any AI model or the authors: all formal proofs are checked by the Lean 4 kernel, and all finite certificates are checked by four independent zero-float implementations including the native Lean 4 executable `VerifyCert.lean`.
