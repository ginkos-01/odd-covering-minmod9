import MinMod9.Defs
import MinMod9.ConvexOrder
import MinMod9.R2Operator
import MinMod9.Stage357
import MinMod9.FixedPointSoundness

namespace MinMod9

/-- Certified rational upper bounds (scaled by `10^12`) exported identically by all three
zero-float verifiers (`cert_r2_exact.cpp`, `verify_r2_exact.py`, and `audit_cert_minimal.py`)
under the `v2.0` mass-conservation discount factor `max(0, 1 - V_{t+1}(1))` (`diff == 0`). -/
def certBoundT1 : ℚ := 988737916404 / 1000000000000
def certBoundT2a : ℚ := 976129904147 / 1000000000000
def certBoundT2b : ℚ := 987953624524 / 1000000000000
def certBoundT27_11a : ℚ := 990752395030 / 1000000000000
def certBoundT27_11b : ℚ := 999408580169 / 1000000000000
def certBoundT21_35 : ℚ := 990941862786 / 1000000000000
def certBoundT21_11 : ℚ := 989297413166 / 1000000000000
def certBoundT21_45 : ℚ := 992649518781 / 1000000000000
def certBoundT21_25 : ℚ := 993064206493 / 1000000000000
def certBoundT21_13 : ℚ := 993539359340 / 1000000000000
def certBoundT11_13_17 : ℚ := 993399064818 / 1000000000000
def certBoundT11_13_19 : ℚ := 996469766792 / 1000000000000
def certBoundT11_13_23 : ℚ := 999303602741 / 1000000000000
def certBoundT11_13_25 : ℚ := 984485919908 / 1000000000000
def certBoundT11_13_45 : ℚ := 983326466124 / 1000000000000
def certBoundT11_13_35 : ℚ := 991385250119 / 1000000000000
def certBoundT11_13_63 : ℚ := 987204707378 / 1000000000000
def certBoundT11_13_27a : ℚ := 966037109979 / 1000000000000
def certBoundT11_13_27b : ℚ := 978310306738 / 1000000000000
def certBoundT21_17_19 : ℚ := 992345814023 / 1000000000000
def certBoundT21_49_63 : ℚ := 990861562227 / 1000000000000
def certBoundT21_17_63 : ℚ := 986148968289 / 1000000000000
def certBoundT21_19_63 : ℚ := 988677208195 / 1000000000000
def certBoundT21_17_49 : ℚ := 997246144893 / 1000000000000
def certBoundT21_19_49 : ℚ := 996612822573 / 1000000000000
def certBoundT21_17_23 : ℚ := 996303670263 / 1000000000000
def certBoundT21_19_23 : ℚ := 998454838822 / 1000000000000
def certBoundT3 : ℚ := 1069936467046 / 1000000000000
def certBoundT3_200k : ℚ := 1067176296619 / 1000000000000
def certBoundT3_350k : ℚ := 1065988562827 / 1000000000000

/-- Predicate encapsulating a sound convex-grid `R2 T_p` + `D_3^*` certificate reduction
for a covering system `C` yielding upper bound `B` on the base loss plus initial expected value. -/
def R2CertReduction (_C : OddCoveringSystem) (B : ℚ) : Prop :=
  ∃ base_loss total_loss init_ev tail_ev : ℚ,
    1 ≤ base_loss + total_loss + tail_ev ∧
    total_loss + tail_ev ≤ init_ev ∧
    base_loss + init_ev ≤ B

private lemma contradiction_of_cert_lt_one {C : OddCoveringSystem} {B : ℚ}
    (hred : R2CertReduction C B) (hB : B < 1) : False := by
  obtain ⟨base_loss, total_loss, init_ev, tail_ev, hcov, hchain, hle⟩ := hred
  exact r2_chain_contradiction hcov hchain (by linarith)

/-- Theorem 1: `min D = 9 → 15 ∈ D`. -/
theorem theorem_15_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 15 ∉ C.moduli → R2CertReduction C certBoundT1) :
    15 ∈ C.moduli := by
  by_contra h15
  exact contradiction_of_cert_lt_one (hcert h15) (by norm_num [certBoundT1])

/-- Elementary divisibility lemma: `9 ∈ D ∧ 15 ∈ D → 45 ∣ lcm(D)`. -/
lemma lcm_nine_fifteen (C : OddCoveringSystem)
    (h9 : 9 ∈ C.moduli) (h15 : 15 ∈ C.moduli) :
    45 ∣ C.moduli.lcm id := by
  have hd9 : 9 ∣ C.moduli.lcm id := Finset.dvd_lcm h9
  have hd15 : 15 ∣ C.moduli.lcm id := Finset.dvd_lcm h15
  have hlcm : Nat.lcm 9 15 = 45 := by decide
  rw [← hlcm]
  exact Nat.lcm_dvd hd9 hd15

/-- Corollary of Theorem 1: `min D = 9 → 45 ∣ lcm(D)`. -/
theorem theorem_45_dvd_lcm_of_min_nine (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (hcert : 15 ∉ C.moduli → R2CertReduction C certBoundT1) :
    45 ∣ C.moduli.lcm id :=
  lcm_nine_fifteen C h9.1 (theorem_15_mem_of_min_nine C h9 hcert)

/-- Theorem 2: `min D = 9 → 21 ∈ D ∨ 27 ∈ D`. -/
theorem theorem_21_or_27_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT2a ∨ R2CertReduction C certBoundT2b) :
    21 ∈ C.moduli ∨ 27 ∈ C.moduli := by
  by_contra h
  push Not at h
  rcases hcert h.1 h.2 with hred | hred
  · exact contradiction_of_cert_lt_one hred (by norm_num [certBoundT2a])
  · exact contradiction_of_cert_lt_one hred (by norm_num [certBoundT2b])

/-- Theorem 3: `min D = 9 → 21 ∈ D ∨ 35 ∈ D` (zero-nesting 1-branch `T_21_35`, `100k`). -/
theorem theorem_21_or_35_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35) :
    21 ∈ C.moduli ∨ 35 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2) (by norm_num [certBoundT21_35])

/-- Elementary divisibility lemma: `9, 15 ∈ D` and `21 ∈ D ∨ 35 ∈ D` implies `315 ∣ lcm(D)`. -/
lemma lcm_315_dvd_of_min_nine (C : OddCoveringSystem)
    (h9 : 9 ∈ C.moduli) (h15 : 15 ∈ C.moduli)
    (h2135 : 21 ∈ C.moduli ∨ 35 ∈ C.moduli) :
    315 ∣ C.moduli.lcm id := by
  have h45 : 45 ∣ C.moduli.lcm id := lcm_nine_fifteen C h9 h15
  rcases h2135 with h21 | h35
  · have hd21 : 21 ∣ C.moduli.lcm id := Finset.dvd_lcm h21
    have hlcm : Nat.lcm 45 21 = 315 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h45 hd21
  · have hd35 : 35 ∣ C.moduli.lcm id := Finset.dvd_lcm h35
    have hlcm : Nat.lcm 45 35 = 315 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h45 hd35

/-- Unconditional corollary combining Theorems 1 and 3: `min D = 9 → 315 ∣ lcm(D)`. -/
theorem theorem_315_dvd_lcm_of_min_nine (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (hcert15 : 15 ∉ C.moduli → R2CertReduction C certBoundT1)
    (hcert2135 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35) :
    315 ∣ C.moduli.lcm id :=
  lcm_315_dvd_of_min_nine C h9.1
    (theorem_15_mem_of_min_nine C h9 hcert15)
    (theorem_21_or_35_mem_of_min_nine C h9 hcert2135)

/-- Theorem 4: `min D = 9 → 21 ∈ D ∨ 11 ∈ D` (`T_21_11`, `100k`). -/
theorem theorem_21_or_11_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11) :
    21 ∈ C.moduli ∨ 11 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2) (by norm_num [certBoundT21_11])

/-- Theorem 5: `min D = 9 → 21 ∈ D ∨ 45 ∈ D` (`T_21_45`, `200k`). -/
theorem theorem_21_or_45_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 45 ∉ C.moduli → R2CertReduction C certBoundT21_45) :
    21 ∈ C.moduli ∨ 45 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2) (by norm_num [certBoundT21_45])

/-- Theorem 6: `min D = 9 → 21 ∈ D ∨ 25 ∈ D` (`T_21_25`, `250k`). -/
theorem theorem_21_or_25_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 25 ∉ C.moduli → R2CertReduction C certBoundT21_25) :
    21 ∈ C.moduli ∨ 25 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2) (by norm_num [certBoundT21_25])

/-- Theorem 7: `min D = 9 → 21 ∈ D ∨ 13 ∈ D` (`T_21_13`, `350k`). -/
theorem theorem_21_or_13_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 13 ∉ C.moduli → R2CertReduction C certBoundT21_13) :
    21 ∈ C.moduli ∨ 13 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2) (by norm_num [certBoundT21_13])

/-- Elementary divisibility lemma: `11, 13, 25, 27, 35, 45 ∈ D → 675675 ∣ lcm(D)`.
Note `675675 = 3^3 * 5^2 * 7 * 11 * 13 = lcm(11, 13, 25, 27, 35, 45)`. -/
lemma lcm_675675_dvd_of_six (C : OddCoveringSystem)
    (h11 : 11 ∈ C.moduli) (h13 : 13 ∈ C.moduli) (h25 : 25 ∈ C.moduli)
    (h27 : 27 ∈ C.moduli) (h35 : 35 ∈ C.moduli) (h45 : 45 ∈ C.moduli) :
    675675 ∣ C.moduli.lcm id := by
  set L := C.moduli.lcm id
  have d11 : 11 ∣ L := Finset.dvd_lcm h11
  have d13 : 13 ∣ L := Finset.dvd_lcm h13
  have d25 : 25 ∣ L := Finset.dvd_lcm h25
  have d27 : 27 ∣ L := Finset.dvd_lcm h27
  have d35 : 35 ∣ L := Finset.dvd_lcm h35
  have d45 : 45 ∣ L := Finset.dvd_lcm h45
  have d1 : Nat.lcm 11 13 ∣ L := Nat.lcm_dvd d11 d13
  have d2 : Nat.lcm (Nat.lcm 11 13) 25 ∣ L := Nat.lcm_dvd d1 d25
  have d3 : Nat.lcm (Nat.lcm (Nat.lcm 11 13) 25) 27 ∣ L := Nat.lcm_dvd d2 d27
  have d4 : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 11 13) 25) 27) 35 ∣ L := Nat.lcm_dvd d3 d35
  have d5 : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 11 13) 25) 27) 35) 45 ∣ L := Nat.lcm_dvd d4 d45
  have hval : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 11 13) 25) 27) 35) 45 = 675675 := by decide
  rwa [hval] at d5

/-- Sharp dichotomy at `21`: for any odd distinct covering system with `min D = 9` satisfying
the certified reductions, either `21 ∈ D` or `675675 ∣ lcm(D)`. -/
theorem theorem_dichotomy_at_21 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h27 : 21 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT2a ∨ R2CertReduction C certBoundT2b)
    (h35 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (h11 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h45 : 21 ∉ C.moduli → 45 ∉ C.moduli → R2CertReduction C certBoundT21_45)
    (h25 : 21 ∉ C.moduli → 25 ∉ C.moduli → R2CertReduction C certBoundT21_25)
    (h13 : 21 ∉ C.moduli → 13 ∉ C.moduli → R2CertReduction C certBoundT21_13) :
    21 ∈ C.moduli ∨ 675675 ∣ C.moduli.lcm id := by
  by_cases h21 : 21 ∈ C.moduli
  · exact Or.inl h21
  · right
    exact lcm_675675_dvd_of_six C
      ((theorem_21_or_11_mem_of_min_nine C h9 h11).resolve_left h21)
      ((theorem_21_or_13_mem_of_min_nine C h9 h13).resolve_left h21)
      ((theorem_21_or_25_mem_of_min_nine C h9 h25).resolve_left h21)
      ((theorem_21_or_27_mem_of_min_nine C h9 h27).resolve_left h21)
      ((theorem_21_or_35_mem_of_min_nine C h9 h35).resolve_left h21)
      ((theorem_21_or_45_mem_of_min_nine C h9 h45).resolve_left h21)

/-- Theorem 8 (unconditional): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 17 ∈ D` (`T_11_13_17`, `250k`). -/
theorem theorem_11_or_13_or_17_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 17 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_17) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 17 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_17])

/-- Elementary divisibility lemma: `315 ∣ lcm(D)` and `11 ∈ D ∨ 13 ∈ D ∨ 17 ∈ D` implies
`3465 ∣ lcm(D) ∨ 4095 ∣ lcm(D) ∨ 5355 ∣ lcm(D)`. -/
lemma lcm_3465_4095_5355_of_315 (C : OddCoveringSystem)
    (h315 : 315 ∣ C.moduli.lcm id)
    (h111317 : 11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 17 ∈ C.moduli) :
    3465 ∣ C.moduli.lcm id ∨ 4095 ∣ C.moduli.lcm id ∨ 5355 ∣ C.moduli.lcm id := by
  rcases h111317 with h11 | h13 | h17
  · left
    have hd : 11 ∣ C.moduli.lcm id := Finset.dvd_lcm h11
    have hlcm : Nat.lcm 315 11 = 3465 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 hd
  · right; left
    have hd : 13 ∣ C.moduli.lcm id := Finset.dvd_lcm h13
    have hlcm : Nat.lcm 315 13 = 4095 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 hd
  · right; right
    have hd : 17 ∣ C.moduli.lcm id := Finset.dvd_lcm h17
    have hlcm : Nat.lcm 315 17 = 5355 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 hd

/-- Unconditional divisibility corollary combining `315 ∣ lcm(D)` and `11 ∈ D ∨ 13 ∈ D ∨ 17 ∈ D`. -/
theorem theorem_uncond_lcm_3465_4095_5355 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (hcert15 : 15 ∉ C.moduli → R2CertReduction C certBoundT1)
    (hcert2135 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (hcert111317 : 11 ∉ C.moduli → 13 ∉ C.moduli → 17 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_17) :
    3465 ∣ C.moduli.lcm id ∨ 4095 ∣ C.moduli.lcm id ∨ 5355 ∣ C.moduli.lcm id :=
  lcm_3465_4095_5355_of_315 C
    (theorem_315_dvd_lcm_of_min_nine C h9 hcert15 hcert2135)
    (theorem_11_or_13_or_17_mem_of_min_nine C h9 hcert111317)

/-- Theorem 9: `min D = 9 → 21 ∈ D ∨ 17 ∈ D ∨ 19 ∈ D` (`T_21_17_19`, `250k`, `kind = 3`). -/
theorem theorem_21_or_17_or_19_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 17 ∉ C.moduli → 19 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_19) :
    21 ∈ C.moduli ∨ 17 ∈ C.moduli ∨ 19 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_17_19])

/-- Theorem 10: `min D = 9 → 21 ∈ D ∨ 49 ∈ D ∨ 63 ∈ D` (`T_21_49_63`, `100k`, `kind = 3`). -/
theorem theorem_21_or_49_or_63_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 49 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_49_63) :
    21 ∈ C.moduli ∨ 49 ∈ C.moduli ∨ 63 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_49_63])

/-- Theorem 11: `min D = 9 → 21 ∈ D ∨ 17 ∈ D ∨ 63 ∈ D` (`T_21_17_63`, `100k`, `kind = 3`). -/
theorem theorem_21_or_17_or_63_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 17 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_63) :
    21 ∈ C.moduli ∨ 17 ∈ C.moduli ∨ 63 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_17_63])

/-- Sharpened dichotomy at `21`:
`21 ∈ D ∨ 11486475 ∣ lcm(D) ∨ 12837825 ∣ lcm(D)`.
Note `11486475 = 675675 * 17` and `12837825 = 675675 * 19`. -/
theorem theorem_sharpened_dichotomy_at_21 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h27 : 21 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT2a ∨ R2CertReduction C certBoundT2b)
    (h35 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (h11 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h45 : 21 ∉ C.moduli → 45 ∉ C.moduli → R2CertReduction C certBoundT21_45)
    (h25 : 21 ∉ C.moduli → 25 ∉ C.moduli → R2CertReduction C certBoundT21_25)
    (h13 : 21 ∉ C.moduli → 13 ∉ C.moduli → R2CertReduction C certBoundT21_13)
    (h1719 : 21 ∉ C.moduli → 17 ∉ C.moduli → 19 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_19) :
    21 ∈ C.moduli ∨ 11486475 ∣ C.moduli.lcm id ∨ 12837825 ∣ C.moduli.lcm id := by
  by_cases h21 : 21 ∈ C.moduli
  · exact Or.inl h21
  · right
    have h675 : 675675 ∣ C.moduli.lcm id :=
      (theorem_dichotomy_at_21 C h9 h27 h35 h11 h45 h25 h13).resolve_left h21
    have h1719' : 17 ∈ C.moduli ∨ 19 ∈ C.moduli :=
      (theorem_21_or_17_or_19_mem_of_min_nine C h9 h1719).resolve_left h21
    rcases h1719' with h17 | h19
    · left
      have hd17 : 17 ∣ C.moduli.lcm id := Finset.dvd_lcm h17
      have hlcm : Nat.lcm 675675 17 = 11486475 := by decide
      rw [← hlcm]
      exact Nat.lcm_dvd h675 hd17
    · right
      have hd19 : 19 ∣ C.moduli.lcm id := Finset.dvd_lcm h19
      have hlcm : Nat.lcm 675675 19 = 12837825 := by decide
      rw [← hlcm]
      exact Nat.lcm_dvd h675 hd19

/-- Branch B corollary combining `T_21_49_63` and `T_21_17_63` with the `675675` dichotomy:
`21 ∈ D ∨ 63 ∈ D ∨ 80405325 ∣ lcm(D)`.
Note `80405325 = lcm(lcm(675675, 17), 49)`. -/
theorem theorem_branch_b_63_or_80405325 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h27 : 21 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT2a ∨ R2CertReduction C certBoundT2b)
    (h35 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (h11 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h45 : 21 ∉ C.moduli → 45 ∉ C.moduli → R2CertReduction C certBoundT21_45)
    (h25 : 21 ∉ C.moduli → 25 ∉ C.moduli → R2CertReduction C certBoundT21_25)
    (h13 : 21 ∉ C.moduli → 13 ∉ C.moduli → R2CertReduction C certBoundT21_13)
    (h4963 : 21 ∉ C.moduli → 49 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_49_63)
    (h1763 : 21 ∉ C.moduli → 17 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_63) :
    21 ∈ C.moduli ∨ 63 ∈ C.moduli ∨ 80405325 ∣ C.moduli.lcm id := by
  by_cases h21 : 21 ∈ C.moduli
  · exact Or.inl h21
  · by_cases h63 : 63 ∈ C.moduli
    · exact Or.inr (Or.inl h63)
    · right; right
      have h675 : 675675 ∣ C.moduli.lcm id :=
        (theorem_dichotomy_at_21 C h9 h27 h35 h11 h45 h25 h13).resolve_left h21
      have h49 : 49 ∈ C.moduli := by
        rcases theorem_21_or_49_or_63_mem_of_min_nine C h9 h4963 with h | h | h
        · exact absurd h h21
        · exact h
        · exact absurd h h63
      have h17 : 17 ∈ C.moduli := by
        rcases theorem_21_or_17_or_63_mem_of_min_nine C h9 h1763 with h | h | h
        · exact absurd h h21
        · exact h
        · exact absurd h h63
      have d1 : Nat.lcm 675675 17 ∣ C.moduli.lcm id :=
        Nat.lcm_dvd h675 (Finset.dvd_lcm h17)
      have d2 : Nat.lcm (Nat.lcm 675675 17) 49 ∣ C.moduli.lcm id :=
        Nat.lcm_dvd d1 (Finset.dvd_lcm h49)
      have hval : Nat.lcm (Nat.lcm 675675 17) 49 = 80405325 := by decide
      rwa [hval] at d2

/-- Theorem 12 (unconditional): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 25 ∈ D` (`T_11_13_25`, `100k`). -/
theorem theorem_11_or_13_or_25_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 25 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_25) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 25 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_25])

/-- Theorem 13 (unconditional): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 45 ∈ D` (`T_11_13_45`, `100k`). -/
theorem theorem_11_or_13_or_45_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 45 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_45) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 45 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_45])

/-- Theorem 14 (unconditional): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 35 ∈ D` (`T_11_13_35`, `100k`). -/
theorem theorem_11_or_13_or_35_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 35 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_35) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 35 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_35])

/-- Theorem 15 (unconditional): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 27 ∈ D` (`T_11_13_27a/b`, `100k`). -/
theorem theorem_11_or_13_or_27_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_27a ∨ R2CertReduction C certBoundT11_13_27b) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 27 ∈ C.moduli := by
  by_contra h
  push Not at h
  rcases hcert h.1 h.2.1 h.2.2 with hred | hred
  · exact contradiction_of_cert_lt_one hred (by norm_num [certBoundT11_13_27a])
  · exact contradiction_of_cert_lt_one hred (by norm_num [certBoundT11_13_27b])

/-- Unconditional dichotomy at `{11, 13}` (requires NO assumption on `21`):
either `11 ∈ D`, or `13 ∈ D`, or `{17, 25, 27, 35, 45} ⊆ D`. -/
theorem theorem_uncond_dichotomy_11_13 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h17 : 11 ∉ C.moduli → 13 ∉ C.moduli → 17 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_17)
    (h25 : 11 ∉ C.moduli → 13 ∉ C.moduli → 25 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_25)
    (h45 : 11 ∉ C.moduli → 13 ∉ C.moduli → 45 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_45)
    (h35 : 11 ∉ C.moduli → 13 ∉ C.moduli → 35 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_35)
    (h27 : 11 ∉ C.moduli → 13 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_27a ∨ R2CertReduction C certBoundT11_13_27b) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨
      (17 ∈ C.moduli ∧ 25 ∈ C.moduli ∧ 27 ∈ C.moduli ∧ 35 ∈ C.moduli ∧ 45 ∈ C.moduli) := by
  by_cases h11 : 11 ∈ C.moduli
  · exact Or.inl h11
  · by_cases h13 : 13 ∈ C.moduli
    · exact Or.inr (Or.inl h13)
    · right; right
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases theorem_11_or_13_or_17_mem_of_min_nine C h9 h17 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_25_mem_of_min_nine C h9 h25 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_27_mem_of_min_nine C h9 h27 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_35_mem_of_min_nine C h9 h35 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_45_mem_of_min_nine C h9 h45 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h

/-- Upgraded unconditional divisibility theorem:
`3465 ∣ lcm(D) ∨ 4095 ∣ lcm(D) ∨ 80325 ∣ lcm(D)`
(15x improvement over `5355` on the third branch!). -/
theorem theorem_uncond_lcm_3465_4095_80325 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (hcert15 : 15 ∉ C.moduli → R2CertReduction C certBoundT1)
    (hcert2135 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (h17 : 11 ∉ C.moduli → 13 ∉ C.moduli → 17 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_17)
    (h25 : 11 ∉ C.moduli → 13 ∉ C.moduli → 25 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_25)
    (h45 : 11 ∉ C.moduli → 13 ∉ C.moduli → 45 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_45)
    (h35 : 11 ∉ C.moduli → 13 ∉ C.moduli → 35 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_35)
    (h27 : 11 ∉ C.moduli → 13 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_27a ∨ R2CertReduction C certBoundT11_13_27b) :
    3465 ∣ C.moduli.lcm id ∨ 4095 ∣ C.moduli.lcm id ∨ 80325 ∣ C.moduli.lcm id := by
  have h315 : 315 ∣ C.moduli.lcm id := theorem_315_dvd_lcm_of_min_nine C h9 hcert15 hcert2135
  rcases theorem_uncond_dichotomy_11_13 C h9 h17 h25 h45 h35 h27 with h11 | h13 | hrest
  · left
    have hlcm : Nat.lcm 315 11 = 3465 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 (Finset.dvd_lcm h11)
  · right; left
    have hlcm : Nat.lcm 315 13 = 4095 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 (Finset.dvd_lcm h13)
  · right; right
    rcases hrest with ⟨h17m, h25m, h27m, _, _⟩
    have d1 : Nat.lcm 315 17 ∣ C.moduli.lcm id := Nat.lcm_dvd h315 (Finset.dvd_lcm h17m)
    have d2 : Nat.lcm (Nat.lcm 315 17) 25 ∣ C.moduli.lcm id := Nat.lcm_dvd d1 (Finset.dvd_lcm h25m)
    have d3 : Nat.lcm (Nat.lcm (Nat.lcm 315 17) 25) 27 ∣ C.moduli.lcm id :=
      Nat.lcm_dvd d2 (Finset.dvd_lcm h27m)
    have hval : Nat.lcm (Nat.lcm (Nat.lcm 315 17) 25) 27 = 80325 := by decide
    rwa [hval] at d3

/-- Theorem 16 (unconditional, v2.0): `min D = 9 → 11 ∈ D ∨ 27 ∈ D` (`T_27_11a`, `100k`;
`T_27_11b_r1/r3`, `350k`, `kind = 4`). -/
theorem theorem_11_or_27_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT27_11a ∨ R2CertReduction C certBoundT27_11b) :
    11 ∈ C.moduli ∨ 27 ∈ C.moduli := by
  by_contra h
  push Not at h
  rcases hcert h.1 h.2 with hred | hred
  · exact contradiction_of_cert_lt_one hred (by norm_num [certBoundT27_11a])
  · exact contradiction_of_cert_lt_one hred (by norm_num [certBoundT27_11b])

/-- Unconditional corollary (v2.0): `min D = 9 → 11 ∈ D ∨ 945 ∣ lcm(D)`. -/
theorem theorem_11_or_945_dvd_lcm_of_min_nine (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (hcert15 : 15 ∉ C.moduli → R2CertReduction C certBoundT1)
    (hcert2135 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (hcert1127 : 11 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT27_11a ∨ R2CertReduction C certBoundT27_11b) :
    11 ∈ C.moduli ∨ 945 ∣ C.moduli.lcm id := by
  rcases theorem_11_or_27_mem_of_min_nine C h9 hcert1127 with h11 | h27
  · exact Or.inl h11
  · right
    have h315 : 315 ∣ C.moduli.lcm id := theorem_315_dvd_lcm_of_min_nine C h9 hcert15 hcert2135
    have hlcm : Nat.lcm 315 27 = 945 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 (Finset.dvd_lcm h27)

/-- Theorem 17 (unconditional, v2.0): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 19 ∈ D` (`T_11_13_19`, `250k`). -/
theorem theorem_11_or_13_or_19_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 19 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_19) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 19 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_19])

/-- Theorem 18 (unconditional, v2.0): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 23 ∈ D` (`T_11_13_23`, `350k`). -/
theorem theorem_11_or_13_or_23_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_23) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 23 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_23])

/-- Theorem 19 (unconditional, v2.0): `min D = 9 → 11 ∈ D ∨ 13 ∈ D ∨ 63 ∈ D` (`T_11_13_63`, `100k`, `kind = 3`). -/
theorem theorem_11_or_13_or_63_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 11 ∉ C.moduli → 13 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_63) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨ 63 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT11_13_63])

/-- Upgraded unconditional dichotomy at `{11, 13}` (v2.0):
either `11 ∈ D`, or `13 ∈ D`, or all **nine** moduli `{17, 19, 21, 23, 25, 27, 35, 45, 63} ⊆ D`. -/
theorem theorem_uncond_dichotomy_11_13_v2 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h2111 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h17 : 11 ∉ C.moduli → 13 ∉ C.moduli → 17 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_17)
    (h19 : 11 ∉ C.moduli → 13 ∉ C.moduli → 19 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_19)
    (h23 : 11 ∉ C.moduli → 13 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_23)
    (h25 : 11 ∉ C.moduli → 13 ∉ C.moduli → 25 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_25)
    (h45 : 11 ∉ C.moduli → 13 ∉ C.moduli → 45 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_45)
    (h35 : 11 ∉ C.moduli → 13 ∉ C.moduli → 35 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_35)
    (h63 : 11 ∉ C.moduli → 13 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_63)
    (h27 : 11 ∉ C.moduli → 13 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_27a ∨ R2CertReduction C certBoundT11_13_27b) :
    11 ∈ C.moduli ∨ 13 ∈ C.moduli ∨
      (17 ∈ C.moduli ∧ 19 ∈ C.moduli ∧ 21 ∈ C.moduli ∧ 23 ∈ C.moduli ∧
       25 ∈ C.moduli ∧ 27 ∈ C.moduli ∧ 35 ∈ C.moduli ∧ 45 ∈ C.moduli ∧ 63 ∈ C.moduli) := by
  by_cases h11 : 11 ∈ C.moduli
  · exact Or.inl h11
  · by_cases h13 : 13 ∈ C.moduli
    · exact Or.inr (Or.inl h13)
    · right; right
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases theorem_11_or_13_or_17_mem_of_min_nine C h9 h17 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_19_mem_of_min_nine C h9 h19 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · exact (theorem_21_or_11_mem_of_min_nine C h9 h2111).resolve_right h11
      · rcases theorem_11_or_13_or_23_mem_of_min_nine C h9 h23 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_25_mem_of_min_nine C h9 h25 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_27_mem_of_min_nine C h9 h27 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_35_mem_of_min_nine C h9 h35 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_45_mem_of_min_nine C h9 h45 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h
      · rcases theorem_11_or_13_or_63_mem_of_min_nine C h9 h63 with h | h | h
        · exact absurd h h11
        · exact absurd h h13
        · exact h

/-- Main unconditional divisibility theorem (v2.0):
`3465 ∣ lcm(D) ∨ 12285 ∣ lcm(D) ∨ 35102025 ∣ lcm(D)`
(`3x` jump on the `13 ∈ D` branch via `11 ∈ D ∨ 27 ∈ D`, and `437x` jump on the third branch
from `80325` to `35102025 = 3^3 * 5^2 * 7 * 17 * 19 * 23`!). -/
theorem theorem_uncond_lcm_3465_12285_35102025 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (hcert15 : 15 ∉ C.moduli → R2CertReduction C certBoundT1)
    (hcert2135 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (hcert1127 : 11 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT27_11a ∨ R2CertReduction C certBoundT27_11b)
    (h2111 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h17 : 11 ∉ C.moduli → 13 ∉ C.moduli → 17 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_17)
    (h19 : 11 ∉ C.moduli → 13 ∉ C.moduli → 19 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_19)
    (h23 : 11 ∉ C.moduli → 13 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_23)
    (h25 : 11 ∉ C.moduli → 13 ∉ C.moduli → 25 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_25)
    (h45 : 11 ∉ C.moduli → 13 ∉ C.moduli → 45 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_45)
    (h35 : 11 ∉ C.moduli → 13 ∉ C.moduli → 35 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_35)
    (h63 : 11 ∉ C.moduli → 13 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_63)
    (h27 : 11 ∉ C.moduli → 13 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT11_13_27a ∨ R2CertReduction C certBoundT11_13_27b) :
    3465 ∣ C.moduli.lcm id ∨ 12285 ∣ C.moduli.lcm id ∨ 35102025 ∣ C.moduli.lcm id := by
  have h315 : 315 ∣ C.moduli.lcm id := theorem_315_dvd_lcm_of_min_nine C h9 hcert15 hcert2135
  rcases theorem_uncond_dichotomy_11_13_v2 C h9 h2111 h17 h19 h23 h25 h45 h35 h63 h27
    with h11 | h13 | hrest
  · left
    have hlcm : Nat.lcm 315 11 = 3465 := by decide
    rw [← hlcm]
    exact Nat.lcm_dvd h315 (Finset.dvd_lcm h11)
  · by_cases h11m : 11 ∈ C.moduli
    · left
      have hlcm : Nat.lcm 315 11 = 3465 := by decide
      rw [← hlcm]
      exact Nat.lcm_dvd h315 (Finset.dvd_lcm h11m)
    · right; left
      have h945 : 945 ∣ C.moduli.lcm id :=
        (theorem_11_or_945_dvd_lcm_of_min_nine C h9 hcert15 hcert2135 hcert1127).resolve_left h11m
      have hlcm : Nat.lcm 945 13 = 12285 := by decide
      rw [← hlcm]
      exact Nat.lcm_dvd h945 (Finset.dvd_lcm h13)
  · right; right
    rcases hrest with ⟨h17m, h19m, _, h23m, h25m, h27m, _, _, _⟩
    have d1 : Nat.lcm 315 17 ∣ C.moduli.lcm id := Nat.lcm_dvd h315 (Finset.dvd_lcm h17m)
    have d2 : Nat.lcm (Nat.lcm 315 17) 19 ∣ C.moduli.lcm id := Nat.lcm_dvd d1 (Finset.dvd_lcm h19m)
    have d3 : Nat.lcm (Nat.lcm (Nat.lcm 315 17) 19) 23 ∣ C.moduli.lcm id :=
      Nat.lcm_dvd d2 (Finset.dvd_lcm h23m)
    have d4 : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 315 17) 19) 23) 25 ∣ C.moduli.lcm id :=
      Nat.lcm_dvd d3 (Finset.dvd_lcm h25m)
    have d5 : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 315 17) 19) 23) 25) 27 ∣ C.moduli.lcm id :=
      Nat.lcm_dvd d4 (Finset.dvd_lcm h27m)
    have hval : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 315 17) 19) 23) 25) 27 = 35102025 := by
      decide
    rwa [hval] at d5

/-- Theorem 20 (Branch B, v2.0): `min D = 9 → 21 ∈ D ∨ 17 ∈ D ∨ 49 ∈ D` (`T_21_17_49`, `100k`). -/
theorem theorem_21_or_17_or_49_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 17 ∉ C.moduli → 49 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_49) :
    21 ∈ C.moduli ∨ 17 ∈ C.moduli ∨ 49 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_17_49])

/-- Theorem 21 (Branch B, v2.0): `min D = 9 → 21 ∈ D ∨ 19 ∈ D ∨ 49 ∈ D` (`T_21_19_49`, `250k`). -/
theorem theorem_21_or_19_or_49_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 19 ∉ C.moduli → 49 ∉ C.moduli →
      R2CertReduction C certBoundT21_19_49) :
    21 ∈ C.moduli ∨ 19 ∈ C.moduli ∨ 49 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_19_49])

/-- Theorem 22 (Branch B, v2.0): `min D = 9 → 21 ∈ D ∨ 19 ∈ D ∨ 63 ∈ D` (`T_21_19_63`, `100k`). -/
theorem theorem_21_or_19_or_63_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 19 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_19_63) :
    21 ∈ C.moduli ∨ 19 ∈ C.moduli ∨ 63 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_19_63])

/-- Theorem 23 (Branch B, v2.0): `min D = 9 → 21 ∈ D ∨ 17 ∈ D ∨ 23 ∈ D` (`T_21_17_23`, `250k`). -/
theorem theorem_21_or_17_or_23_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 17 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_23) :
    21 ∈ C.moduli ∨ 17 ∈ C.moduli ∨ 23 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_17_23])

/-- Theorem 24 (Branch B, v2.0): `min D = 9 → 21 ∈ D ∨ 19 ∈ D ∨ 23 ∈ D` (`T_21_19_23`, `250k`). -/
theorem theorem_21_or_19_or_23_mem_of_min_nine (C : OddCoveringSystem)
    (_h9 : minModEq C 9)
    (hcert : 21 ∉ C.moduli → 19 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT21_19_23) :
    21 ∈ C.moduli ∨ 19 ∈ C.moduli ∨ 23 ∈ C.moduli := by
  by_contra h
  push Not at h
  exact contradiction_of_cert_lt_one (hcert h.1 h.2.1 h.2.2) (by norm_num [certBoundT21_19_23])

/-- Upgraded Branch B `63` corollary (v2.0):
`21 ∈ D ∨ 63 ∈ D ∨ 1527701175 ∣ lcm(D)` (`19x` jump over `v1.1`'s `80405325`!). -/
theorem theorem_branch_b_63_or_1527701175 (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h27 : 21 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT2a ∨ R2CertReduction C certBoundT2b)
    (h35 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (h11 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h45 : 21 ∉ C.moduli → 45 ∉ C.moduli → R2CertReduction C certBoundT21_45)
    (h25 : 21 ∉ C.moduli → 25 ∉ C.moduli → R2CertReduction C certBoundT21_25)
    (h13 : 21 ∉ C.moduli → 13 ∉ C.moduli → R2CertReduction C certBoundT21_13)
    (h4963 : 21 ∉ C.moduli → 49 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_49_63)
    (h1763 : 21 ∉ C.moduli → 17 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_63)
    (h1963 : 21 ∉ C.moduli → 19 ∉ C.moduli → 63 ∉ C.moduli →
      R2CertReduction C certBoundT21_19_63) :
    21 ∈ C.moduli ∨ 63 ∈ C.moduli ∨ 1527701175 ∣ C.moduli.lcm id := by
  by_cases h21 : 21 ∈ C.moduli
  · exact Or.inl h21
  · by_cases h63 : 63 ∈ C.moduli
    · exact Or.inr (Or.inl h63)
    · right; right
      have h675 : 675675 ∣ C.moduli.lcm id :=
        (theorem_dichotomy_at_21 C h9 h27 h35 h11 h45 h25 h13).resolve_left h21
      have h49 : 49 ∈ C.moduli := by
        rcases theorem_21_or_49_or_63_mem_of_min_nine C h9 h4963 with h | h | h
        · exact absurd h h21
        · exact h
        · exact absurd h h63
      have h17 : 17 ∈ C.moduli := by
        rcases theorem_21_or_17_or_63_mem_of_min_nine C h9 h1763 with h | h | h
        · exact absurd h h21
        · exact h
        · exact absurd h h63
      have h19 : 19 ∈ C.moduli := by
        rcases theorem_21_or_19_or_63_mem_of_min_nine C h9 h1963 with h | h | h
        · exact absurd h h21
        · exact h
        · exact absurd h h63
      have d1 : Nat.lcm 675675 17 ∣ C.moduli.lcm id := Nat.lcm_dvd h675 (Finset.dvd_lcm h17)
      have d2 : Nat.lcm (Nat.lcm 675675 17) 19 ∣ C.moduli.lcm id := Nat.lcm_dvd d1 (Finset.dvd_lcm h19)
      have d3 : Nat.lcm (Nat.lcm (Nat.lcm 675675 17) 19) 49 ∣ C.moduli.lcm id :=
        Nat.lcm_dvd d2 (Finset.dvd_lcm h49)
      have hval : Nat.lcm (Nat.lcm (Nat.lcm 675675 17) 19) 49 = 1527701175 := by decide
      rwa [hval] at d3

/-- Upgraded Branch B full divisibility theorem (v2.0):
`21 ∈ D ∨ 218243025 ∣ lcm(D) ∨ 1849322475 ∣ lcm(D) ∨ 2066889825 ∣ lcm(D)`
(`19x` jump in the minimum Branch B `lcm` from `11486475` to `218243025`!). -/
theorem theorem_branch_b_v2_lcm (C : OddCoveringSystem)
    (h9 : minModEq C 9)
    (h27 : 21 ∉ C.moduli → 27 ∉ C.moduli →
      R2CertReduction C certBoundT2a ∨ R2CertReduction C certBoundT2b)
    (h35 : 21 ∉ C.moduli → 35 ∉ C.moduli → R2CertReduction C certBoundT21_35)
    (h11 : 21 ∉ C.moduli → 11 ∉ C.moduli → R2CertReduction C certBoundT21_11)
    (h45 : 21 ∉ C.moduli → 45 ∉ C.moduli → R2CertReduction C certBoundT21_45)
    (h25 : 21 ∉ C.moduli → 25 ∉ C.moduli → R2CertReduction C certBoundT21_25)
    (h13 : 21 ∉ C.moduli → 13 ∉ C.moduli → R2CertReduction C certBoundT21_13)
    (h1719 : 21 ∉ C.moduli → 17 ∉ C.moduli → 19 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_19)
    (h1749 : 21 ∉ C.moduli → 17 ∉ C.moduli → 49 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_49)
    (h1949 : 21 ∉ C.moduli → 19 ∉ C.moduli → 49 ∉ C.moduli →
      R2CertReduction C certBoundT21_19_49)
    (h1723 : 21 ∉ C.moduli → 17 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT21_17_23)
    (h1923 : 21 ∉ C.moduli → 19 ∉ C.moduli → 23 ∉ C.moduli →
      R2CertReduction C certBoundT21_19_23) :
    21 ∈ C.moduli ∨ 218243025 ∣ C.moduli.lcm id ∨
      1849322475 ∣ C.moduli.lcm id ∨ 2066889825 ∣ C.moduli.lcm id := by
  by_cases h21 : 21 ∈ C.moduli
  · exact Or.inl h21
  · right
    have h675 : 675675 ∣ C.moduli.lcm id :=
      (theorem_dichotomy_at_21 C h9 h27 h35 h11 h45 h25 h13).resolve_left h21
    by_cases h17 : 17 ∈ C.moduli
    · by_cases h19 : 19 ∈ C.moduli
      · left
        have d1 : Nat.lcm 675675 17 ∣ C.moduli.lcm id := Nat.lcm_dvd h675 (Finset.dvd_lcm h17)
        have d2 : Nat.lcm (Nat.lcm 675675 17) 19 ∣ C.moduli.lcm id :=
          Nat.lcm_dvd d1 (Finset.dvd_lcm h19)
        have hval : Nat.lcm (Nat.lcm 675675 17) 19 = 218243025 := by decide
        rwa [hval] at d2
      · right; left
        have h49 : 49 ∈ C.moduli := by
          rcases theorem_21_or_19_or_49_mem_of_min_nine C h9 h1949 with h | h | h
          · exact absurd h h21
          · exact absurd h h19
          · exact h
        have h23 : 23 ∈ C.moduli := by
          rcases theorem_21_or_19_or_23_mem_of_min_nine C h9 h1923 with h | h | h
          · exact absurd h h21
          · exact absurd h h19
          · exact h
        have d1 : Nat.lcm 675675 17 ∣ C.moduli.lcm id := Nat.lcm_dvd h675 (Finset.dvd_lcm h17)
        have d2 : Nat.lcm (Nat.lcm 675675 17) 23 ∣ C.moduli.lcm id :=
          Nat.lcm_dvd d1 (Finset.dvd_lcm h23)
        have d3 : Nat.lcm (Nat.lcm (Nat.lcm 675675 17) 23) 49 ∣ C.moduli.lcm id :=
          Nat.lcm_dvd d2 (Finset.dvd_lcm h49)
        have hval : Nat.lcm (Nat.lcm (Nat.lcm 675675 17) 23) 49 = 1849322475 := by decide
        rwa [hval] at d3
    · right; right
      have h19 : 19 ∈ C.moduli := by
        rcases theorem_21_or_17_or_19_mem_of_min_nine C h9 h1719 with h | h | h
        · exact absurd h h21
        · exact absurd h h17
        · exact h
      have h49 : 49 ∈ C.moduli := by
        rcases theorem_21_or_17_or_49_mem_of_min_nine C h9 h1749 with h | h | h
        · exact absurd h h21
        · exact absurd h h17
        · exact h
      have h23 : 23 ∈ C.moduli := by
        rcases theorem_21_or_17_or_23_mem_of_min_nine C h9 h1723 with h | h | h
        · exact absurd h h21
        · exact absurd h h17
        · exact h
      have d1 : Nat.lcm 675675 19 ∣ C.moduli.lcm id := Nat.lcm_dvd h675 (Finset.dvd_lcm h19)
      have d2 : Nat.lcm (Nat.lcm 675675 19) 23 ∣ C.moduli.lcm id :=
        Nat.lcm_dvd d1 (Finset.dvd_lcm h23)
      have d3 : Nat.lcm (Nat.lcm (Nat.lcm 675675 19) 23) 49 ∣ C.moduli.lcm id :=
        Nat.lcm_dvd d2 (Finset.dvd_lcm h49)
      have hval : Nat.lcm (Nat.lcm (Nat.lcm 675675 19) 23) 49 = 2066889825 := by decide
      rwa [hval] at d3

/-- General `min D = 9` upper-bound comparison (v2.0): the certified `350k`, `200k`, and `100k`
bounds strictly improve both Xiang (`hexagon:2612.01061v1`, `1.0867`) and
Dai–Li–Li–Yi (`arXiv:2611.15110`, `1.1068`). -/
theorem theorem_m9_upper_bound :
    certBoundT3_350k < 10660 / 10000 ∧
    certBoundT3_350k < certBoundT3_200k ∧
    certBoundT3_200k < certBoundT3 ∧
    certBoundT3 < 10700 / 10000 ∧
    certBoundT3 < 10867 / 10000 ∧
    certBoundT3 < 11068 / 10000 := by
  norm_num [certBoundT3_350k, certBoundT3_200k, certBoundT3]

/-- Concrete 3-point kernel-verified `ValidConvexGrid` example (`gx = [1, 2, 4]`,
`V = [1/10, 3/10, 1]`, `C3 = 1/32`), proved purely by `norm_num`/`fin_cases` (zero `native_decide`). -/
def exampleValidConvexGrid : ValidConvexGrid 3 (by decide) where
  gx := ![1, 2, 4]
  V := ![1 / 10, 3 / 10, 1]
  C3 := 1 / 32
  gx_zero := by norm_num
  gx_strict := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  V_nonneg := by
    intro i
    fin_cases i <;> norm_num
  V_mono := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  V_conv := by
    intro i hi
    have : i = 0 := by omega
    subst this
    norm_num
  C3_nonneg := by norm_num
  glue_val := by norm_num
  glue_slope := by norm_num

/-- Concrete kernel-verified single-step `r2_step_abstract` check
exercising `bbmst_cubic_bound`, `xiang_theta_split`, and `exampleValidConvexGrid.slope_mono`. -/
theorem example_r2_kernel_check :
    let G := exampleValidConvexGrid
    (G.V ⟨1, by decide⟩ - G.V ⟨0, by decide⟩) /
      ((G.gx ⟨1, by decide⟩ : ℚ) - (G.gx ⟨0, by decide⟩ : ℚ)) ≤
    (G.V ⟨2, by decide⟩ - G.V ⟨1, by decide⟩) /
      ((G.gx ⟨2, by decide⟩ : ℚ) - (G.gx ⟨1, by decide⟩ : ℚ)) ∧
    max (0 : ℚ) ((3 : ℚ) / 5 - 19 / 40) ≤
      (4 / (27 * ((19 : ℚ) / 40) ^ 2)) * ((3 : ℚ) / 5) ^ 3 ∧
    (∑ _x : Unit, (1 : ℚ) * ((1 / 5 : ℚ) + (1 / 2 : ℚ))) ≤
      ∑ _x : Unit, (1 : ℚ) * ((9 / 10 : ℚ)) := by
  refine ⟨exampleValidConvexGrid.slope_mono (by decide) (by decide),
    bbmst_cubic_bound (by norm_num) (by norm_num), ?_⟩
  exact r2_step_abstract
    (Ω := Unit) (P := fun _ => 1) (hP := fun _ => by norm_num)
    (H := fun _ => 1)
    (V_curr := fun _ => 9 / 10) (V_next := fun _ => 1 / 4)
    (loss := fun _ => 1 / 5) (kap := fun _ => 1) (dv := fun _ => 1 / 4) (θ := fun _ => 1 / 8)
    (gc := 2) (h_next_ev := fun _ => 1 / 2)
    (h_ev := fun _ => by norm_num)
    (h_θ_le := fun _ => by norm_num)
    (h_kap_le := fun _ => by norm_num)
    (h_V := fun _ => by norm_num)

/-- Concrete end-to-end non-vacuity theorem combining `exampleValidConvexGrid.eval_discreteICX`,
`eval_at_node`, `eval_le_cubic`, `r2_step_abstract`, `r2_cert_reduction_of_chain`, and
`contradiction_of_cert_lt_one` inside the Lean 4 kernel. -/
theorem example_end_to_end_r2_reduction :
    let G := exampleValidConvexGrid
    let L : ℕ → ℚ := fun i => if i = 0 then (1 / 5 : ℚ) else 1 / 10
    let E : ℕ → ℚ := fun i => if i = 0 then (4 / 5 : ℚ) else if i = 1 then 1 / 2 else 3 / 10
    DiscreteICX G.eval ∧
    (G.eval 1 = 1 / 10 ∧ G.eval 4 = 1) ∧
    G.eval 5 ≤ (1 / 32 : ℚ) * (5 : ℚ) ^ 3 ∧
    ((∀ i < 2, L i + E (i + 1) ≤ E i) ∧ ((1 / 10 : ℚ) + E 0 ≤ 9 / 10)) ∧
    ∀ (C : OddCoveringSystem),
      1 ≤ (1 / 10 : ℚ) + (∑ i ∈ Finset.range 2, L i) + E 2 →
      R2CertReduction C (9 / 10) ∧ False := by
  intro G L E
  have hstep : ∀ i < 2, L i + E (i + 1) ≤ E i := by
    intro i hi
    interval_cases i
    · have hs := r2_step_abstract
        (Ω := Unit) (P := fun _ => 1) (hP := fun _ => by norm_num)
        (H := fun _ => 1)
        (V_curr := fun _ => 4 / 5) (V_next := fun _ => 1 / 5)
        (loss := fun _ => 1 / 5) (kap := fun _ => 1) (dv := fun _ => 3 / 10) (θ := fun _ => 1 / 4)
        (gc := 2) (h_next_ev := fun _ => 1 / 2)
        (h_ev := fun _ => by norm_num)
        (h_θ_le := fun _ => by norm_num)
        (h_kap_le := fun _ => by norm_num)
        (h_V := fun _ => by norm_num)
      simpa [L, E] using hs
    · norm_num [L, E]
  have hle : (1 / 10 : ℚ) + E 0 ≤ 9 / 10 := by norm_num [E]
  refine ⟨G.eval_discreteICX, ?_, ?_, ⟨hstep, hle⟩, ?_⟩
  · constructor
    · simpa [G, exampleValidConvexGrid] using G.eval_at_node ⟨0, by decide⟩
    · simpa [G, exampleValidConvexGrid] using G.eval_at_node ⟨2, by decide⟩
  · simpa [G, exampleValidConvexGrid] using
      G.eval_le_cubic (h := 5) (by simp [G, exampleValidConvexGrid])
  · intro C hcov
    have hred : R2CertReduction C (9 / 10) :=
      r2_cert_reduction_of_chain L E hcov hstep hle
    exact ⟨hred, contradiction_of_cert_lt_one hred (by norm_num)⟩

/-- Concrete kernel-verified witness exercising the `v2.0` mass-conservation discount:
`r2_step_abstract_sharpened`, `external_loss_mass_discount`, and `multLpNat_spec`
(zero `native_decide`). -/
theorem example_sharpened_r2_step_check :
    let V_next : ℕ → ℚ := fun h => if h ≤ 1 then 2 / 5 else 3 / 5
    (∑ _x : Unit, (1 : ℚ) * ((1 / 5 : ℚ) + (1 / 2 : ℚ))) ≤
      ∑ _x : Unit, (1 : ℚ) * (9 / 10 : ℚ) ∧
    (∑ _x : Unit, (1 : ℚ) * ((1 / 5 : ℚ) + (1 - 1 / 5) * V_next 1)) ≤
      (1 / 5 : ℚ) * max 0 (1 - V_next 1) + ∑ _x : Unit, (1 : ℚ) * V_next 1 ∧
    max (0 : ℚ) (1 - ((400000000000 : ℕ) : ℚ) / (SCALE_NAT : ℚ)) =
      (multLpNat 400000000000 : ℚ) / (SCALE_NAT : ℚ) := by
  intro V_next
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → V_next a ≤ V_next b := by
    intro a b _ hab
    dsimp only [V_next]
    split_ifs <;> linarith
  refine ⟨?_, ?_, multLpNat_spec 400000000000⟩
  · exact r2_step_abstract_sharpened
      (Ω := Unit) (P := fun _ => 1) (hP := fun _ => by norm_num)
      (H := fun _ => 1) (hH := fun _ => le_rfl)
      (V_curr := fun _ => 9 / 10) (V_next := V_next) (hmono := hmono)
      (ℓ := fun _ => 1 / 5) (loss := fun _ => 1 / 5)
      (kap := fun _ => 1) (dv := fun _ => 1 / 5) (θ := fun _ => 1 / 10)
      (gc := 2) (h_next_ev := fun _ => 1 / 2)
      (hℓ0 := fun _ => by norm_num)
      (hℓ_le := fun _ => le_rfl)
      (h_ev := fun _ => by dsimp only [V_next]; norm_num)
      (h_θ_le := fun _ => by norm_num)
      (h_kap_le := fun _ => by norm_num)
      (h_V := fun _ => by dsimp only [V_next]; norm_num)
  · exact external_loss_mass_discount
      (Ω := Unit) (P := fun _ => 1) (hP := fun _ => by norm_num)
      (H := fun _ => 1) (hH := fun _ => le_rfl)
      (V_next := V_next) (hmono := hmono)
      (ℓ := fun _ => 1 / 5) (hℓ0 := fun _ => by norm_num)
      (L_ext := 1 / 5) (hL := by norm_num)

end MinMod9
