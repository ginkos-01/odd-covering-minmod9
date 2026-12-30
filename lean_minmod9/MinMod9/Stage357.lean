import MinMod9.Defs
import MinMod9.R2Operator

namespace MinMod9

/-- Finite geometric sum: `∑_{k=a}^{e} 3^{-k} ≤ (3/2) * 3^{-a}` for all `a ≥ 1`. -/
lemma geom_sum_three_le (a e : ℕ) :
    ∑ k ∈ Finset.Icc a e, (1 : ℚ) / (3 : ℚ) ^ k ≤ (3 / 2 : ℚ) / (3 : ℚ) ^ a := by
  by_cases hae : e < a
  · rw [Finset.Icc_eq_empty_of_lt (by omega : e < a), Finset.sum_empty]
    positivity
  · have hclosed : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc a (a + m), (1 : ℚ) / (3 : ℚ) ^ k =
          ((3 : ℚ) / 2) / (3 : ℚ) ^ a * (1 - (1 : ℚ) / (3 : ℚ) ^ (m + 1)) := by
      intro m
      induction m with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, zero_add, pow_one]
        have : (3 : ℚ) ^ a ≠ 0 := by positivity
        field_simp
        ring
      | succ m ih =>
        rw [show Finset.Icc a (a + (m + 1)) = insert (a + (m + 1)) (Finset.Icc a (a + m)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ih]
        have h1 : (3 : ℚ) ^ a ≠ 0 := by positivity
        have h2 : (3 : ℚ) ^ m ≠ 0 := by positivity
        rw [pow_add, pow_succ, pow_succ]
        field_simp
        ring
    have heq : e = a + (e - a) := by omega
    rw [heq, hclosed (e - a)]
    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (3 : ℚ) ^ (e - a + 1) := by positivity
    have hpref : (0 : ℚ) ≤ ((3 : ℚ) / 2) / (3 : ℚ) ^ a := by positivity
    nlinarith

/-- Finite geometric sum: `∑_{k=a}^{e} 5^{-k} ≤ (5/4) * 5^{-a}` for all `a ≥ 1`. -/
lemma geom_sum_five_le (a e : ℕ) :
    ∑ k ∈ Finset.Icc a e, (1 : ℚ) / (5 : ℚ) ^ k ≤ (5 / 4 : ℚ) / (5 : ℚ) ^ a := by
  by_cases hae : e < a
  · rw [Finset.Icc_eq_empty_of_lt (by omega : e < a), Finset.sum_empty]
    positivity
  · have hclosed : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc a (a + m), (1 : ℚ) / (5 : ℚ) ^ k =
          ((5 : ℚ) / 4) / (5 : ℚ) ^ a * (1 - (1 : ℚ) / (5 : ℚ) ^ (m + 1)) := by
      intro m
      induction m with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, zero_add, pow_one]
        have : (5 : ℚ) ^ a ≠ 0 := by positivity
        field_simp
        ring
      | succ m ih =>
        rw [show Finset.Icc a (a + (m + 1)) = insert (a + (m + 1)) (Finset.Icc a (a + m)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ih]
        have h1 : (5 : ℚ) ^ a ≠ 0 := by positivity
        have h2 : (5 : ℚ) ^ m ≠ 0 := by positivity
        rw [pow_add, pow_succ, pow_succ]
        field_simp
        ring
    have heq : e = a + (e - a) := by omega
    rw [heq, hclosed (e - a)]
    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (5 : ℚ) ^ (e - a + 1) := by positivity
    have hpref : (0 : ℚ) ≤ ((5 : ℚ) / 4) / (5 : ℚ) ^ a := by positivity
    nlinarith

/-- Standard Stage-3 survivor measure bound when `min D ≥ 9` (`3 ∉ D`):
removing any subset of `{a_{3^k} mod 3^k : 2 ≤ k ≤ e}` leaves at least `(5/6) * 3^e` survivors,
so every residue class mod `3^k` (`k ≤ e`) has measure at most `(6/5) / 3^k`. -/
theorem stage3_std_m9_density (e : ℕ) (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ e) (r : ℤ) :
    let S := Finset.univ.filter fun x : Fin (3 ^ e) =>
      ∀ f ∈ Finset.Icc 2 e, ¬ ((x.val : ℤ) ≡ a f [ZMOD (3 ^ f : ℕ)])
    (5 / 6 : ℚ) * (3 : ℚ) ^ e ≤ (S.card : ℚ) ∧
    ((resClass 3 e k r ∩ S).card : ℚ) / (S.card : ℚ) ≤ (6 / 5 : ℚ) / (3 : ℚ) ^ k := by
  intro S
  have hcov : (Finset.univ : Finset (Fin (3 ^ e))) =
      S ∪ (Finset.Icc 2 e).biUnion (fun f => resClass 3 e f (a f)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, S, Finset.mem_filter, Finset.mem_biUnion,
      resClass, true_and, true_iff]
    by_cases h : ∀ f ∈ Finset.Icc 2 e, ¬ ((x.val : ℤ) ≡ a f [ZMOD (3 ^ f : ℕ)])
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have hcard_tot : (3 : ℚ) ^ e ≤ (S.card : ℚ) +
      ∑ f ∈ Finset.Icc 2 e, (3 : ℚ) ^ (e - f) := by
    have hu : (Finset.univ : Finset (Fin (3 ^ e))).card ≤
        S.card + ((Finset.Icc 2 e).biUnion (fun f => resClass 3 e f (a f))).card := by
      rw [hcov]; exact Finset.card_union_le _ _
    have hb : ((Finset.Icc 2 e).biUnion (fun f => resClass 3 e f (a f))).card ≤
        ∑ f ∈ Finset.Icc 2 e, 3 ^ (e - f) := by
      calc ((Finset.Icc 2 e).biUnion (fun f => resClass 3 e f (a f))).card
          ≤ ∑ f ∈ Finset.Icc 2 e, (resClass 3 e f (a f)).card := Finset.card_biUnion_le
        _ ≤ ∑ f ∈ Finset.Icc 2 e, 3 ^ (e - f) := Finset.sum_le_sum fun f hf =>
            card_resClass_le 3 e f (by decide) (Finset.mem_Icc.1 hf).2 (a f)
    have hcard_u : (Finset.univ : Finset (Fin (3 ^ e))).card = 3 ^ e := by simp
    have hnat : 3 ^ e ≤ S.card + ∑ f ∈ Finset.Icc 2 e, 3 ^ (e - f) := by omega
    exact_mod_cast hnat
  have hsum_le : ∑ f ∈ Finset.Icc 2 e, (3 : ℚ) ^ (e - f) ≤ (1 / 6 : ℚ) * (3 : ℚ) ^ e := by
    have hrewrite : ∑ f ∈ Finset.Icc 2 e, (3 : ℚ) ^ (e - f) =
        (3 : ℚ) ^ e * ∑ f ∈ Finset.Icc 2 e, (1 : ℚ) / (3 : ℚ) ^ f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hfe : f ≤ e := (Finset.mem_Icc.1 hf).2
      have hpow : (3 : ℚ) ^ (e - f) * (3 : ℚ) ^ f = (3 : ℚ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hfe]
      have hpf : (3 : ℚ) ^ f ≠ 0 := by positivity
      field_simp
      exact hpow
    rw [hrewrite]
    have hg := geom_sum_three_le 2 e
    norm_num [one_div] at hg
    simp only [one_div]
    have h3e : (0 : ℚ) ≤ (3 : ℚ) ^ e := by positivity
    nlinarith
  have hS_ge : (5 / 6 : ℚ) * (3 : ℚ) ^ e ≤ (S.card : ℚ) := by linarith
  refine ⟨hS_ge, ?_⟩
  have hS_pos : (0 : ℚ) < (S.card : ℚ) := by
    have : (0 : ℚ) < (3 : ℚ) ^ e := by positivity
    linarith
  have hnum_le : ((resClass 3 e k r ∩ S).card : ℚ) ≤ (3 : ℚ) ^ (e - k) := by
    have h1 : (resClass 3 e k r ∩ S).card ≤ (resClass 3 e k r).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : (resClass 3 e k r).card ≤ 3 ^ (e - k) :=
      card_resClass_le 3 e k (by decide) hk r
    exact_mod_cast le_trans h1 h2
  have h3k_pos : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  rw [div_le_div_iff₀ hS_pos h3k_pos]
  have hpow : (3 : ℚ) ^ (e - k) * (3 : ℚ) ^ k = (3 : ℚ) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  nlinarith

/-- Exact Stage-5 excess loss arithmetic for Theorem 1 (`min D = 9, 15 ∉ D`):
at `δ_5 = 1/20` (`c_5 = 20/19`),
`(20/19) * ((1/20) * (2/5) + (1/4) * (1/5)) = 7/95`. -/
lemma stage5_15out_exact_value :
    ((20 : ℚ) / 19) * ((1 / 20 : ℚ) * (2 / 5) + (1 / 4 : ℚ) * (1 / 5)) = 7 / 95 := by
  norm_num

/-- Exact Stage-5 excess loss arithmetic for Theorem 3a (`min D = 9`, general):
at `δ_5 = 1/20` (`c_5 = 20/19`),
`(20/19) * ((1/4) * (3/5)) = 3/19`. -/
lemma stage5_gen_m9_exact_value :
    ((20 : ℚ) / 19) * ((1 / 4 : ℚ) * (3 / 5)) = 3 / 19 := by
  norm_num

/-- Exact Mod-9 branch distortion bounds for Theorem 2 (`min D = 9, 27 ∉ D`). -/
lemma mod9_27out_distortion_case_a :
    1 / (1 - (1 / 18 : ℚ)) = 18 / 17 ∧
    (1 / 8 : ℚ) * (18 / 17) = 9 / 68 ∧
    ((3 : ℚ) / 8) + (1 / 8) + (9 / 68) * (1 / 2) = 77 / 136 ∧
    ((20 : ℚ) / 19) * ((1 / 4 : ℚ) * (77 / 136)) = 385 / 2584 := by
  norm_num

lemma mod9_27out_distortion_case_b :
    1 / (1 - ((1 / 9 : ℚ) + 1 / 18)) = 6 / 5 ∧
    1 / (1 - (1 / 18 : ℚ)) = 18 / 17 ∧
    ((15 : ℚ) / 134) * (6 / 5) = 9 / 67 ∧
    ((17 : ℚ) / 134) * (18 / 17) = 9 / 67 ∧
    ((15 : ℚ) / 134) + 7 * ((17 : ℚ) / 134) = 1 ∧
    ((20 : ℚ) / 19) * ((1 / 4 : ℚ) * ((51 : ℚ) / 134 + 17 / 134 + 9 / 134)) = 385 / 2546 := by
  norm_num

/-- Mod-9 branch distortion theorem when `27 ∉ D` and we delete `a_9 mod 9`:
in any branch `B_r` (`r mod 9 ≠ a_9 mod 9`) avoiding `{a_{3^k} : k ≥ 4}`, the total removed
relative density is `θ_r = ∑_{k≥4, a_{3^k} ∈ B_r} 3^{-(k-2)}`, and:
- `∑_{r ∈ R_9} θ_r ≤ 1/6`,
- if `81 ∉ D` or `a_{81} ∉ B_r`, then `θ_r ≤ 1/18` so `g_r ≤ 18/17`,
- if `a_{81} ∈ B_r`, then `θ_r ≤ 1/9 + 1/18 = 1/6` so `g_r ≤ 6/5`. -/
lemma mod9_branch_theta_sum_le (e : ℕ) :
    ∑ k ∈ Finset.Icc 4 e, (1 : ℚ) / (3 : ℚ) ^ (k - 2) ≤ 1 / 6 := by
  have hshift : ∑ k ∈ Finset.Icc 4 e, (1 : ℚ) / (3 : ℚ) ^ (k - 2) =
      ∑ j ∈ Finset.Icc 2 (e - 2), (1 : ℚ) / (3 : ℚ) ^ j := by
    refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 2, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro _ _; rfl
  rw [hshift]
  have h := geom_sum_three_le 2 (e - 2)
  norm_num [one_div] at h
  simpa only [one_div] using h

lemma mod9_branch_theta_ge5_le (e : ℕ) :
    ∑ k ∈ Finset.Icc 5 e, (1 : ℚ) / (3 : ℚ) ^ (k - 2) ≤ 1 / 18 := by
  have hshift : ∑ k ∈ Finset.Icc 5 e, (1 : ℚ) / (3 : ℚ) ^ (k - 2) =
      ∑ j ∈ Finset.Icc 3 (e - 2), (1 : ℚ) / (3 : ℚ) ^ j := by
    refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 2, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro _ _; rfl
  rw [hshift]
  have h := geom_sum_three_le 3 (e - 2)
  norm_num [one_div] at h
  simpa only [one_div] using h

/-- Elementary dominance bound for `D_3^*`:
for uniform `w_r = 1/8` across the 8 non-zero branches mod 9, ANY `(a_1, a_2)` choice
satisfies `#{r ∈ R_9 : r ≡ a_1 (3)} ≤ 3` and `#{r ∈ R_9 : r = a_2} ≤ 1`. -/
lemma mod9_max_mod3_card (a1 : Fin 3) :
    (Finset.univ.filter fun r : Fin 8 => (r.val + 1) % 3 = a1.val).card ≤ 3 := by
  fin_cases a1 <;> decide

/-- Exact elementary tail growth bound for `δ_t = 19/40` (`c = 40/21`):
for all `p ≥ 9999991`, `c * (7 p^2 - 2 p + 1) / (p - 1)^2 ≤ 14`. -/
theorem tail_growth_bound {p : ℚ} (hp : 9999991 ≤ p) :
    ((40 : ℚ) / 21) * (7 * p ^ 2 - 2 * p + 1) / (p - 1) ^ 2 ≤ 14 := by
  have hden : 0 < (p - 1) ^ 2 := by
    have : 0 < p - 1 := by linarith
    positivity
  rw [div_le_iff₀ hden]
  -- 14 * (p - 1)^2 - (40/21) * (7 p^2 - 2 p + 1) = (2/3) * p^2 - (508/21) * p + (254/21) > 0
  nlinarith

/-- Bernoulli inequality step used in the elementary Rosser tail bound:
for every `n ≥ 1`, `1 + 7 / (6 * n) ≤ (1 + 1 / n) ^ (7 / 6)`. -/
theorem tail_bernoulli_step (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) + (7 : ℝ) / (6 * (n : ℝ)) ≤ (1 + (1 : ℝ) / (n : ℝ)) ^ ((7 : ℝ) / 6) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (6 : ℝ) / 7) (w₂ := (1 : ℝ) / 7)
    (p₁ := (1 : ℝ) + (7 : ℝ) / (6 * (n : ℝ))) (p₂ := (1 : ℝ))
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num)
  rw [Real.one_rpow, mul_one] at ham
  have hrhs : (6 : ℝ) / 7 * (1 + 7 / (6 * (n : ℝ))) + 1 / 7 * 1 = 1 + 1 / (n : ℝ) := by
    field_simp
    ring
  rw [hrhs] at ham
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ham (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 6)
  rw [← Real.rpow_mul (by positivity)] at hpow
  norm_num at hpow
  simpa only [one_div] using hpow

/-- Exact Rosser–Bernoulli constant: `(6 / 5) / 12 ^ 3 = 1 / 1440`. -/
lemma tail_rosser_constant :
    ((6 : ℚ) / 5) / (12 : ℚ) ^ 3 = 1 / 1440 := by
  norm_num

/-- Elementary tail integral upper bound:
for every integer `N ≥ 1` and `m ≥ 1`,
`∑_{n=N+1}^{N+m} n^{-11/6} ≤ (6/5) * N^{-5/6}`.
Proved cleanly by telescoping `n^{-11/6} ≤ (6/5) * ((n-1)^{-5/6} - n^{-5/6})` using
weighted AM–GM `Real.geom_mean_le_arith_mean2_weighted`. -/
theorem tail_sum_rpow_le (N m : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range m, ((N + k + 1 : ℕ) : ℝ) ^ (-(11 : ℝ) / 6) ≤
      (6 / 5 : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 6) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ℝ) ^ (-(11 : ℝ) / 6) ≤
        (6 / 5 : ℝ) * ((n : ℝ) ^ (-(5 : ℝ) / 6) - ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 6)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    -- Weighted AM–GM: (n/(n+1))^(5/6) * 1^(1/6) ≤ (5/6)*(n/(n+1)) + 1/6 = 1 - (5/6)/(n+1)
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := (5 : ℝ) / 6) (w₂ := (1 : ℝ) / 6)
      (p₁ := (n : ℝ) / ((n + 1 : ℕ) : ℝ)) (p₂ := (1 : ℝ))
      (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num)
    rw [Real.one_rpow, mul_one] at ham
    have hrhs : (5 : ℝ) / 6 * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) + 1 / 6 * 1 =
        1 - (5 : ℝ) / 6 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [hrhs] at ham
    have hbern : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((5 : ℝ) / 6) ≤
        1 - (5 : ℝ) / 6 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := ham
    -- Multiply (n/(n+1))^(5/6) ≤ 1 - (5/6)/(n+1) by n^(-5/6):
    -- (n+1)^(-5/6) ≤ (1 - (5/6)/(n+1)) * n^(-5/6), hence
    -- n^(-5/6) - (n+1)^(-5/6) ≥ (5/6)/(n+1) * n^(-5/6) ≥ (5/6) * (n+1)^(-11/6).
    have hlhs_eq : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ (-(5 : ℝ) / 6) =
        ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 6) := by
      rw [Real.div_rpow hn_pos.le hn1_pos.le]
      rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]
      norm_num
      rw [← Real.rpow_neg (by positivity)]
    have hstep1 := mul_le_mul_of_nonneg_right hbern (Real.rpow_nonneg hn_pos.le (-(5 : ℝ) / 6))
    rw [hlhs_eq] at hstep1
    have hmono_pow : ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 6) ≤ (n : ℝ) ^ (-(5 : ℝ) / 6) := by
      exact Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)) (by norm_num)
    have hrhs_eq : ((n + 1 : ℕ) : ℝ) ^ (-(11 : ℝ) / 6) =
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 6) := by
      have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div]
      rw [h1, ← Real.rpow_add hn1_pos]
      norm_num
    rw [hrhs_eq]
    have hcoeff : (0 : ℝ) ≤ (5 / 6 : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by positivity
    nlinarith
  have hteles : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((N + k + 1 : ℕ) : ℝ) ^ (-(11 : ℝ) / 6) ≤
        (6 / 5 : ℝ) * ((N : ℝ) ^ (-(5 : ℝ) / 6) - ((N + m : ℕ) : ℝ) ^ (-(5 : ℝ) / 6)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep (N + m) (by omega)
      have heq1 : N + (m + 1) = N + m + 1 := by omega
      rw [heq1]
      linarith
  have hdrop : (0 : ℝ) ≤ ((N + m : ℕ) : ℝ) ^ (-(5 : ℝ) / 6) := by positivity
  linarith [hteles m]

/-- Zero-nesting pointwise Stage-7 bound when `7 ∉ D`, `21 ∉ D`, and `35 ∉ D` (`δ_7 = 1/21`):
since `i3 ≤ 1`, `(1/42) + (1/42)*i3 - 1/21 ≤ 0`, so `max 0 (...) ≤ (1/42)*i5 + (1/6)*w`. -/
lemma zero_nesting_p7_pointwise {i3 i5 w : ℚ} (hi3 : i3 ≤ 1) (hi5 : 0 ≤ i5) (hw : 0 ≤ w) :
    max (0 : ℚ) (1 / 42 + (1 / 42) * i3 + (1 / 42) * i5 + (1 / 6) * w - 1 / 21) ≤
      (1 / 42) * i5 + (1 / 6) * w := by
  refine max_le (by positivity) ?_
  linarith

/-- Zero-nesting pointwise Stage-7 bound when `7 ∉ D` and `21 ∉ D` (`δ_7 = 1/21`). -/
lemma zero_nesting_p7_21out_pointwise {i3 w : ℚ} (hi3 : i3 ≤ 1) (hw : 0 ≤ w) :
    max (0 : ℚ) (1 / 42 + (1 / 42) * i3 + (1 / 6) * w - 1 / 21) ≤ (1 / 6) * w := by
  refine max_le (by positivity) ?_
  linarith

/-- Exact Stage-7 loss when `min D = 9, 21 ∉ D, 35 ∉ D` (`g_5 = 20/19, δ_7 = 1/21`). -/
lemma stage7_21_35_out_exact :
    ((21 : ℚ) / 20) * ((1 / 42) * (4 / 19) + (1 / 6) * (1 / 5 + 1 / 19 + 3 / 19)) = 293 / 3800 := by
  norm_num

/-- Exact Stage-7 loss when `min D = 9, 21 ∉ D` (`g_5 = 20/19, δ_7 = 1/21`). -/
lemma stage7_21_out_exact :
    ((21 : ℚ) / 20) * ((1 / 6) * (1 / 5 + 5 / 19 + 3 / 19)) = 413 / 3800 := by
  norm_num

/-- Exact Stage-5 loss when `min D = 9, 45 ∉ D` (`δ_5 = 1/20, c_5 = 20/19`). -/
lemma stage5_45_out_exact :
    ((20 : ℚ) / 19) * ((1 / 4) * (2 / 5) + (1 / 20) * (2 / 15) + (1 / 4) * (1 / 15)) = 37 / 285 := by
  norm_num

/-- Exact Stage-5 loss when `min D = 9, 25 ∉ D` (`δ_5 = 1/100, c_5 = 100/99`). -/
lemma stage5_25_out_exact :
    ((100 : ℚ) / 99) * ((1 / 4) * (3 / 5)) = 5 / 33 := by
  norm_num

/-- Exact Stage-7 loss when `min D = 9, 21 ∉ D, 25 ∉ D` (`g_5 = 100/99, δ_7 = 1/21`). -/
lemma stage7_21_25_out_exact :
    ((21 : ℚ) / 20) * ((1 / 6) * (1 / 5 + (25 / 99) * (8 / 5))) = 2093 / 19800 := by
  norm_num

/-- General prime geometric tail sum for any `p ≥ 2`. -/
lemma geom_sum_prime_le (p a e : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc a e, (1 : ℚ) / (p : ℚ) ^ k ≤
      ((p : ℚ) / ((p : ℚ) - 1)) / (p : ℚ) ^ a := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  by_cases hae : e < a
  · rw [Finset.Icc_eq_empty_of_lt hae, Finset.sum_empty]
    positivity
  · have hclosed : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc a (a + m), (1 : ℚ) / (p : ℚ) ^ k =
          ((p : ℚ) / ((p : ℚ) - 1)) / (p : ℚ) ^ a * (1 - (1 : ℚ) / (p : ℚ) ^ (m + 1)) := by
      intro m
      induction m with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, zero_add, pow_one]
        have hpa : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a hp_pos.ne'
        have hpne : (p : ℚ) ≠ 0 := hp_pos.ne'
        have hpm1ne : (p : ℚ) - 1 ≠ 0 := hpm1_pos.ne'
        field_simp
      | succ m ih =>
        rw [show Finset.Icc a (a + (m + 1)) = insert (a + (m + 1)) (Finset.Icc a (a + m)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ih]
        have hpa : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a hp_pos.ne'
        have hpm : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m hp_pos.ne'
        have hpne : (p : ℚ) ≠ 0 := hp_pos.ne'
        have hpm1ne : (p : ℚ) - 1 ≠ 0 := hpm1_pos.ne'
        rw [pow_add, pow_succ, pow_succ]
        field_simp
        ring
    have heq : e = a + (e - a) := by omega
    rw [heq, hclosed (e - a)]
    have hnn : (0 : ℚ) ≤ (1 : ℚ) / (p : ℚ) ^ (e - a + 1) := by positivity
    have hpref : (0 : ℚ) ≤ ((p : ℚ) / ((p : ℚ) - 1)) / (p : ℚ) ^ a := by positivity
    nlinarith

/-- Exact excluded-prime fiber bound algebraic identity:
when `p ∉ D`, the `d = 1` divisor contributes at most `1 / (p * (p - 1))` instead of `1 / (p - 1)`. -/
lemma excluded_prime_alpha_eq {p h : ℚ} (hp : p ≠ 0) (hpm1 : p - 1 ≠ 0) :
    (h - 1) * (1 / (p - 1)) + 1 / (p * (p - 1)) = (p * h - (p - 1)) / (p * (p - 1)) := by
  field_simp
  ring

/-- Exact `κ_7(1)` constant when `7, 49 ∉ D` (`α_7(1) ≤ (7/6)/7^3 = 1/294`). -/
lemma drop49_kap7_exact :
    ((7 : ℚ) / 6) / (7 : ℚ) ^ 3 = 1 / 294 ∧
    1 / (1 - (1 / 294 : ℚ)) = 294 / 293 := by
  norm_num

/-- Kernel-verified numerical Rosser threshold check at `N = π(10^7) = 664579`,
`p_N = 9999991`: confirms `p_N > 13 * N` directly in the Lean 4 kernel. -/
theorem rosser_threshold_check : 9999991 > 13 * 664579 := by decide

end MinMod9
