import MinMod9.ConvexOrder

namespace MinMod9

/-- Elementary BBMST cubic inequality:
`∀ x δ : ℚ, 0 ≤ x → 0 < δ → max 0 (x - δ) ≤ (4 / (27 * δ ^ 2)) * x ^ 3`. -/
theorem bbmst_cubic_bound {x δ : ℚ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    max 0 (x - δ) ≤ (4 / (27 * δ ^ 2)) * x ^ 3 := by
  have h1 : 0 ≤ (4 / (27 * δ ^ 2)) * x ^ 3 := by positivity
  refine max_le h1 ?_
  have hd_pos : 0 < 27 * δ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
  -- 4 x^3 - 27 δ^2 (x - δ) = (2x - 3δ)^2 * (x + 3δ) ≥ 0
  have hfac : 4 * x ^ 3 - 27 * δ ^ 2 * (x - δ) = (2 * x - 3 * δ) ^ 2 * (x + 3 * δ) := by ring
  have hnn : 0 ≤ (2 * x - 3 * δ) ^ 2 * (x + 3 * δ) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Xiang `θ`-splitting inequality:
if `0 ≤ θ ≤ dv` and `kap ≤ gc`, then `dv * kap ≤ θ * kap + (dv - θ) * gc`.
In particular, rounding `θ` **down** (toward `0`) is always a sound upper bound! -/
lemma xiang_theta_split {dv θ kap gc : ℚ}
    (hθ_le : θ ≤ dv) (hkap_le : kap ≤ gc) :
    dv * kap ≤ θ * kap + (dv - θ) * gc := by
  nlinarith

/-- Floor-rounding monotonicity for `θ`: if `θ₁ ≤ θ₂` and `kap ≤ gc`,
then using `θ₁` gives an upper bound at least as large as `θ₂`. -/
lemma xiang_theta_anti {dv θ₁ θ₂ kap gc : ℚ}
    (h12 : θ₁ ≤ θ₂) (hkap_le : kap ≤ gc) :
    θ₂ * kap + (dv - θ₂) * gc ≤ θ₁ * kap + (dv - θ₁) * gc := by
  nlinarith

/-- Exact BBMST single-prime fiber soft-twist loss bound:
for any fiber covering fraction `h ∈ [0, a]` (`a ≥ 0`) and threshold `δ ∈ (0, 1)`,
with `τ = 1 - δ`, `c = 1 / τ`, the soft-twist loss satisfies
`1 - (1 - h) / max (1 - δ) (1 - h) ≤ c * max 0 (a - δ)`. -/
lemma soft_twist_loss_le {h a δ : ℚ} (hh : 0 ≤ h) (hha : h ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    1 - (1 - h) / max (1 - δ) (1 - h) ≤ (1 / (1 - δ)) * max 0 (a - δ) := by
  have hτ : 0 < 1 - δ := by linarith
  by_cases hle : h ≤ δ
  · have hm : max (1 - δ) (1 - h) = 1 - h := max_eq_right (by linarith)
    rw [hm, div_self (by linarith), sub_self]
    exact mul_nonneg (by positivity) (le_max_left _ _)
  · push Not at hle
    have hm : max (1 - δ) (1 - h) = 1 - δ := max_eq_left (by linarith)
    rw [hm]
    have heq : 1 - (1 - h) / (1 - δ) = (1 / (1 - δ)) * (h - δ) := by
      field_simp
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (by linarith) (le_max_right 0 (a - δ))

/-- Distortion cap bound on a soft-twisted fiber:
`1 / max (1 - δ) (1 - h) ≤ min (1 / (1 - δ)) (1 / (1 - min a δ))` whenever `h ≤ a < 1` and `δ < 1`. -/
lemma soft_twist_kap_le {h a δ : ℚ} (hha : h ≤ a) (ha1 : a < 1) (hδ1 : δ < 1) :
    1 / max (1 - δ) (1 - h) ≤ 1 / (1 - min a δ) := by
  have h1 : 0 < 1 - min a δ := by
    have : min a δ < 1 := lt_of_le_of_lt (min_le_left _ _) ha1
    linarith
  have h2 : 1 - min a δ ≤ max (1 - δ) (1 - h) := by
    by_cases hle : a ≤ δ
    · rw [min_eq_left hle]
      exact le_trans (by linarith) (le_max_right _ _)
    · push Not at hle
      rw [min_eq_right hle.le]
      exact le_max_left _ _
  exact one_div_le_one_div_of_le h1 h2

/-- Second-order cubic moment growth factor for a prime `q ≥ 3`:
`E[(1 + T_q)^3] ≤ 1 + γ * (7 q^2 - 2 q + 1) / (q - 1)^3`. -/
def m3Factor (q : ℚ) (γ : ℚ) : ℚ :=
  1 + γ * (7 * q ^ 2 - 2 * q + 1) / (q - 1) ^ 3

lemma m3Factor_ge_one {q γ : ℚ} (hq : 3 ≤ q) (hγ : 0 ≤ γ) : 1 ≤ m3Factor q γ := by
  unfold m3Factor
  have hden : 0 < (q - 1) ^ 3 := by
    have : 0 < q - 1 := by linarith
    positivity
  have hnum : 0 ≤ 7 * q ^ 2 - 2 * q + 1 := by nlinarith
  have hfrac : 0 ≤ γ * (7 * q ^ 2 - 2 * q + 1) / (q - 1) ^ 3 :=
    div_nonneg (mul_nonneg hγ hnum) hden.le
  linarith

/-- Finite geometric bound for the third moment of a `q`-power multiplicity variable:
`∑_{t=1}^{m} (q - 1) / q^{t+1} * ((t + 1)^3 - 1) ≤ (7 q^2 - 2 q + 1) / (q - 1)^3`. -/
lemma geom_cube_sum_le (q : ℚ) (hq : 3 ≤ q) (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, ((q - 1) / q ^ (t + 1)) * (((t : ℚ) + 1) ^ 3 - 1) ≤
      (7 * q ^ 2 - 2 * q + 1) / (q - 1) ^ 3 := by
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hclosed : ∀ n : ℕ,
      ∑ t ∈ Finset.Icc 1 n, ((q - 1) / q ^ (t + 1)) * (((t : ℚ) + 1) ^ 3 - 1) =
        (7 * q ^ 2 - 2 * q + 1) / (q - 1) ^ 3 -
        ((((n : ℚ) + 1) ^ 3 - 1) * (q - 1) ^ 3 +
          3 * ((n : ℚ) + 1) ^ 2 * q * (q - 1) ^ 2 +
          3 * ((n : ℚ) + 1) * (q ^ 2 + q) * (q - 1) +
          (q ^ 3 + 4 * q ^ 2 + q)) / ((q - 1) ^ 3 * q ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
        Nat.cast_zero, zero_add, pow_one]
      have hqne : q ≠ 0 := hq_pos.ne'
      have hqm1ne : q - 1 ≠ 0 := hqm1_pos.ne'
      field_simp
      ring
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      push_cast
      have hqne : q ≠ 0 := hq_pos.ne'
      have hqm1ne : q - 1 ≠ 0 := hqm1_pos.ne'
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hqne
      rw [show n + 1 + 1 = n + 2 by omega, show q ^ (n + 2) = q ^ n * q ^ 2 by rw [pow_add],
        show q ^ (n + 1) = q ^ n * q by rw [pow_succ]]
      field_simp
      ring
  rw [hclosed m]
  have hrem_nn : 0 ≤ ((((m : ℚ) + 1) ^ 3 - 1) * (q - 1) ^ 3 +
      3 * ((m : ℚ) + 1) ^ 2 * q * (q - 1) ^ 2 +
      3 * ((m : ℚ) + 1) * (q ^ 2 + q) * (q - 1) +
      (q ^ 3 + 4 * q ^ 2 + q)) / ((q - 1) ^ 3 * q ^ (m + 1)) := by
    apply div_nonneg
    · have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have h1 : 0 ≤ q - 1 := hqm1_pos.le
      have h2 : 0 ≤ ((m : ℚ) + 1) ^ 3 - 1 := by
        rw [show ((m : ℚ) + 1) ^ 3 - 1 = (m : ℚ) ^ 3 + 3 * (m : ℚ) ^ 2 + 3 * (m : ℚ) by ring]
        positivity
      positivity
    · positivity
  linarith

/-- Check that a cross-multiplied integer grid function `(gx, V)` satisfies monotonicity
and discrete convexity on every triple of consecutive grid points, plus boundary glue to `C3 * h^3`. -/
structure ValidConvexGrid (B : ℕ) (hB : 2 ≤ B) where
  gx : Fin B → ℕ
  V : Fin B → ℚ
  C3 : ℚ
  gx_zero : gx ⟨0, by omega⟩ = 1
  gx_strict : ∀ i : ℕ, (hi : i + 1 < B) → gx ⟨i, by omega⟩ < gx ⟨i + 1, hi⟩
  V_nonneg : ∀ i : Fin B, 0 ≤ V i
  V_mono : ∀ i : ℕ, (hi : i + 1 < B) → V ⟨i, by omega⟩ ≤ V ⟨i + 1, hi⟩
  V_conv : ∀ i : ℕ, (hi : i + 2 < B) →
    (V ⟨i + 1, by omega⟩ - V ⟨i, by omega⟩) * ((gx ⟨i + 2, hi⟩ : ℚ) - (gx ⟨i + 1, by omega⟩ : ℚ)) ≤
    (V ⟨i + 2, hi⟩ - V ⟨i + 1, by omega⟩) * ((gx ⟨i + 1, by omega⟩ : ℚ) - (gx ⟨i, by omega⟩ : ℚ))
  C3_nonneg : 0 ≤ C3
  glue_val : V ⟨B - 1, by omega⟩ ≤ C3 * ((gx ⟨B - 1, by omega⟩ : ℚ) ^ 3)
  glue_slope :
    (V ⟨B - 1, by omega⟩ - V ⟨B - 2, by omega⟩) ≤
    3 * C3 * ((gx ⟨B - 1, by omega⟩ : ℚ) ^ 2) *
      ((gx ⟨B - 1, by omega⟩ : ℚ) - (gx ⟨B - 2, by omega⟩ : ℚ))

/-- Slope monotonicity across any two segments of a `ValidConvexGrid`. -/
lemma ValidConvexGrid.slope_mono {B : ℕ} {hB : 2 ≤ B} (G : ValidConvexGrid B hB)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < B) :
    (G.V ⟨i + 1, by omega⟩ - G.V ⟨i, by omega⟩) /
      ((G.gx ⟨i + 1, by omega⟩ : ℚ) - (G.gx ⟨i, by omega⟩ : ℚ)) ≤
    (G.V ⟨j + 1, hj⟩ - G.V ⟨j, by omega⟩) /
      ((G.gx ⟨j + 1, hj⟩ : ℚ) - (G.gx ⟨j, by omega⟩ : ℚ)) := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hprev := ih (by omega)
    refine le_trans hprev ?_
    have hd1 : (0 : ℚ) < (G.gx ⟨m + 1, by omega⟩ : ℚ) - (G.gx ⟨m, by omega⟩ : ℚ) := by
      have := G.gx_strict m (by omega); exact sub_pos.2 (by exact_mod_cast this)
    have hd2 : (0 : ℚ) < (G.gx ⟨m + 2, hj⟩ : ℚ) - (G.gx ⟨m + 1, by omega⟩ : ℚ) := by
      have := G.gx_strict (m + 1) hj; exact sub_pos.2 (by exact_mod_cast this)
    rw [div_le_div_iff₀ hd1 hd2]
    exact G.V_conv m hj

/-- `C3 * h^3` itself is discretely ICX on `h ≥ 1` whenever `C3 ≥ 0`. -/
lemma cubic_discreteICX {C3 : ℚ} (hC3 : 0 ≤ C3) :
    DiscreteICX (fun h : ℕ => C3 * (h : ℚ) ^ 3) where
  mono := fun n _ => by
    have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    push_cast
    have : (n : ℚ) ^ 3 ≤ ((n : ℚ) + 1) ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hC3
  conv := fun n _ => by
    have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    push_cast
    have hdiff : C3 * (((n : ℚ) + 2) ^ 3 - ((n : ℚ) + 1) ^ 3) -
        C3 * (((n : ℚ) + 1) ^ 3 - (n : ℚ) ^ 3) = C3 * (6 * (n : ℚ) + 6) := by ring
    have hnn : 0 ≤ C3 * (6 * (n : ℚ) + 6) := mul_nonneg hC3 (by linarith)
    linarith

/-- One step of the exact BBMST + Xiang `R2 T_p` backward inequality!
Given a finite space `Ω`, weights `P : Ω → ℚ` (`P ≥ 0`), current multiplicity `H : Ω → ℕ` (`H ≥ 1`),
a `DiscreteICX` next value function `V_next : ℕ → ℚ`, and a prime step `(p, δ)` with
`c = 1 / (1 - δ)`, `gc = min p c`:
if `V_curr h ≥ lp(h) + V_next h + θ(h) * kap(h) + (dv(h) - θ(h)) * gc`
where `dv(h) ≥ ∑_{e=1}^{e_max} ((p-1)/p^{e+1}) * (V_next (h * (e + 1)) - V_next h)`,
`0 ≤ θ(h) ≤ dv(h)`, `kap(h) ≤ gc`, and `kap(h)` bounds the soft-twist distortion on fiber `h`,
then the one-step weighted loss plus next expected value is bounded by `∑ x, P x * V_curr (H x)`. -/
theorem r2_step_abstract {Ω : Type*} [Fintype Ω]
    (P : Ω → ℚ) (hP : ∀ x, 0 ≤ P x)
    (H : Ω → ℕ)
    (V_curr V_next : ℕ → ℚ)
    (loss kap dv θ : Ω → ℚ) (gc : ℚ)
    (h_next_ev : Ω → ℚ)
    (h_ev : ∀ x, h_next_ev x ≤ V_next (H x) + kap x * dv x)
    (h_θ_le : ∀ x, θ x ≤ dv x)
    (h_kap_le : ∀ x, kap x ≤ gc)
    (h_V : ∀ x, loss x + V_next (H x) + θ x * kap x + (dv x - θ x) * gc ≤ V_curr (H x)) :
    ∑ x : Ω, P x * (loss x + h_next_ev x) ≤ ∑ x : Ω, P x * V_curr (H x) := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x)
  have h1 := h_ev x
  have h2 := xiang_theta_split (h_θ_le x) (h_kap_le x)
  have h3 := h_V x
  linarith

/-- Pointwise mass-conservation discount inequality:
for any `V : ℕ → ℚ` monotone on `h ≥ 1`, `h ≥ 1`, and `0 ≤ ℓ ≤ lp`,
`ℓ + (1 - ℓ) * V h ≤ V h + lp * max 0 (1 - V 1)`.
This holds unconditionally even under arbitrary anti-correlation between `ℓ` and `h`. -/
lemma soft_twist_mass_le {V : ℕ → ℚ} {h : ℕ} {ℓ lp : ℚ}
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → V a ≤ V b)
    (hh : 1 ≤ h) (hℓ0 : 0 ≤ ℓ) (hℓ_le : ℓ ≤ lp) :
    ℓ + (1 - ℓ) * V h ≤ V h + lp * max 0 (1 - V 1) := by
  have hVh : V 1 ≤ V h := hmono 1 h le_rfl hh
  have hrew : ℓ + (1 - ℓ) * V h = V h + ℓ * (1 - V h) := by ring
  rw [hrew]
  have h1 : 1 - V h ≤ max 0 (1 - V 1) := le_trans (by linarith) (le_max_right _ _)
  have h2 : ℓ * (1 - V h) ≤ ℓ * max 0 (1 - V 1) := mul_le_mul_of_nonneg_left h1 hℓ0
  have h3 : ℓ * max 0 (1 - V 1) ≤ lp * max 0 (1 - V 1) :=
    mul_le_mul_of_nonneg_right hℓ_le (le_max_left _ _)
  linarith

/-- Sharpened one-step `R2 T_p` backward inequality using the unconditionally sound
mass-conservation discount factor `max 0 (1 - V_next 1)`. -/
theorem r2_step_abstract_sharpened {Ω : Type*} [Fintype Ω]
    (P : Ω → ℚ) (hP : ∀ x, 0 ≤ P x)
    (H : Ω → ℕ) (hH : ∀ x, 1 ≤ H x)
    (V_curr V_next : ℕ → ℚ)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → V_next a ≤ V_next b)
    (ℓ loss kap dv θ : Ω → ℚ) (gc : ℚ)
    (h_next_ev : Ω → ℚ)
    (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ_le : ∀ x, ℓ x ≤ loss x)
    (h_ev : ∀ x, h_next_ev x ≤ (1 - ℓ x) * V_next (H x) + kap x * dv x)
    (h_θ_le : ∀ x, θ x ≤ dv x)
    (h_kap_le : ∀ x, kap x ≤ gc)
    (h_V : ∀ x, loss x * max 0 (1 - V_next 1) + V_next (H x) +
      θ x * kap x + (dv x - θ x) * gc ≤ V_curr (H x)) :
    ∑ x : Ω, P x * (ℓ x + h_next_ev x) ≤ ∑ x : Ω, P x * V_curr (H x) := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x)
  have h1 := h_ev x
  have hm := soft_twist_mass_le hmono (hH x) (hℓ0 x) (hℓ_le x)
  have h2 := xiang_theta_split (h_θ_le x) (h_kap_le x)
  have h3 := h_V x
  linarith

/-- External Stage-5 / Stage-7 mass-conservation discount:
if `∑ x, P x * ℓ x ≤ L_ext` and `V_next` is monotone on `h ≥ 1`, then
`∑ x, P x * (ℓ x + (1 - ℓ x) * V_next (H x)) ≤ L_ext * max 0 (1 - V_next 1) + ∑ x, P x * V_next (H x)`. -/
theorem external_loss_mass_discount {Ω : Type*} [Fintype Ω]
    (P : Ω → ℚ) (hP : ∀ x, 0 ≤ P x)
    (H : Ω → ℕ) (hH : ∀ x, 1 ≤ H x)
    (V_next : ℕ → ℚ)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → V_next a ≤ V_next b)
    (ℓ : Ω → ℚ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (L_ext : ℚ) (hL : ∑ x : Ω, P x * ℓ x ≤ L_ext) :
    ∑ x : Ω, P x * (ℓ x + (1 - ℓ x) * V_next (H x)) ≤
      L_ext * max 0 (1 - V_next 1) + ∑ x : Ω, P x * V_next (H x) := by
  have hpt : ∑ x : Ω, P x * (ℓ x + (1 - ℓ x) * V_next (H x)) ≤
      ∑ x : Ω, P x * (V_next (H x) + ℓ x * max 0 (1 - V_next 1)) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x)
    exact soft_twist_mass_le hmono (hH x) (hℓ0 x) le_rfl
  have hrhs : ∑ x : Ω, P x * (V_next (H x) + ℓ x * max 0 (1 - V_next 1)) =
      (∑ x : Ω, P x * ℓ x) * max 0 (1 - V_next 1) + ∑ x : Ω, P x * V_next (H x) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hmul : (∑ x : Ω, P x * ℓ x) * max 0 (1 - V_next 1) ≤ L_ext * max 0 (1 - V_next 1) :=
    mul_le_mul_of_nonneg_right hL (le_max_left _ _)
  linarith

/-- Induction over a finite list of R2 prime steps:
if the base losses plus initial expected value `E[V_0(H_0)]` are strictly `< 1`,
and the covering hypothesis implies `1 ≤ base_loss + ∑ step_loss + E_final[V_tail(H_n)]`,
then `False`. -/
theorem r2_chain_contradiction {base_loss total_loss init_ev tail_ev : ℚ}
    (hcov : 1 ≤ base_loss + total_loss + tail_ev)
    (hchain : total_loss + tail_ev ≤ init_ev)
    (hlt : base_loss + init_ev < 1) :
    False := by
  linarith

section GridEval

variable {B : ℕ} {hB : 2 ≤ B} (G : ValidConvexGrid B hB)

/-- Monotonicity of grid nodes: `i ≤ j → G.gx i ≤ G.gx j`. -/
lemma ValidConvexGrid.gx_mono {i j : ℕ} (hij : i ≤ j) (hj : j < B) :
    G.gx ⟨i, by omega⟩ ≤ G.gx ⟨j, hj⟩ := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have h1 := ih (by omega)
    have h2 : G.gx ⟨m, by omega⟩ < G.gx ⟨m.succ, hj⟩ := by
      simpa only [Nat.succ_eq_add_one] using G.gx_strict m hj
    omega

/-- Strict monotonicity of grid nodes: `i < j → G.gx i < G.gx j`. -/
lemma ValidConvexGrid.gx_lt {i j : ℕ} (hij : i < j) (hj : j < B) :
    G.gx ⟨i, by omega⟩ < G.gx ⟨j, hj⟩ := by
  have h1 := G.gx_mono (by omega : i + 1 ≤ j) hj
  have h2 := G.gx_strict i (by omega)
  omega

/-- Every grid node satisfies `1 ≤ G.gx i`. -/
lemma ValidConvexGrid.one_le_gx (i : Fin B) : 1 ≤ G.gx i := by
  have h0 : G.gx ⟨0, by omega⟩ = 1 := G.gx_zero
  have hm : G.gx ⟨0, by omega⟩ ≤ G.gx i := G.gx_mono (Nat.zero_le i.val) i.isLt
  omega

/-- Segment slope on `[G.gx i, G.gx (i + 1)]`. -/
def ValidConvexGrid.segSlope (i : ℕ) (hi : i + 1 < B) : ℚ :=
  (G.V ⟨i + 1, hi⟩ - G.V ⟨i, by omega⟩) /
    ((G.gx ⟨i + 1, hi⟩ : ℚ) - (G.gx ⟨i, by omega⟩ : ℚ))

/-- Non-negativity of every segment slope. -/
lemma ValidConvexGrid.segSlope_nonneg (i : ℕ) (hi : i + 1 < B) :
    0 ≤ G.segSlope i hi := by
  unfold ValidConvexGrid.segSlope
  have hnum : 0 ≤ G.V ⟨i + 1, hi⟩ - G.V ⟨i, by omega⟩ := sub_nonneg.2 (G.V_mono i hi)
  have hden : 0 < (G.gx ⟨i + 1, hi⟩ : ℚ) - (G.gx ⟨i, by omega⟩ : ℚ) :=
    sub_pos.2 (by exact_mod_cast G.gx_strict i hi)
  exact div_nonneg hnum hden.le

/-- Computable segment lookup returning the largest `i ≤ k` with `G.gx i ≤ n` (default `0`). -/
def ValidConvexGrid.segIdxAux (n : ℕ) : ∀ (k : ℕ), k < B → ℕ
  | 0, _ => 0
  | k + 1, hk =>
    if G.gx ⟨k + 1, hk⟩ ≤ n then k + 1
    else segIdxAux n k (by omega)

lemma ValidConvexGrid.segIdxAux_le (n : ℕ) : ∀ (k : ℕ) (hk : k < B), G.segIdxAux n k hk ≤ k
  | 0, _ => le_rfl
  | k + 1, hk => by
    simp only [ValidConvexGrid.segIdxAux]
    split_ifs
    · exact le_rfl
    · exact le_trans (segIdxAux_le n k (by omega)) (Nat.le_succ k)

lemma ValidConvexGrid.segIdxAux_spec (n : ℕ) :
    ∀ (k : ℕ) (hk : k < B), G.gx ⟨0, by omega⟩ ≤ n →
      G.gx ⟨G.segIdxAux n k hk, by have := G.segIdxAux_le n k hk; omega⟩ ≤ n ∧
        (∀ hlt : G.segIdxAux n k hk < k,
          n < G.gx ⟨G.segIdxAux n k hk + 1, by omega⟩)
  | 0, _, h0 => ⟨h0, fun h => absurd h (Nat.not_lt_zero 0)⟩
  | k + 1, hk, h0 => by
    simp only [ValidConvexGrid.segIdxAux]
    split_ifs with hle
    · exact ⟨hle, fun h => absurd h (lt_irrefl _)⟩
    · have ih := segIdxAux_spec n k (by omega) h0
      refine ⟨ih.1, fun hlt => ?_⟩
      by_cases heq : G.segIdxAux n k (by omega) = k
      · simp only [heq]
        omega
      · exact ih.2 (by have := G.segIdxAux_le n k (by omega); omega)

/-- Active segment index for `n : ℕ` (valid for `1 ≤ n < G.gx ⟨B - 1, _⟩`). -/
def ValidConvexGrid.segIdx (n : ℕ) : ℕ :=
  G.segIdxAux n (B - 2) (by omega)

lemma ValidConvexGrid.segIdx_lt (n : ℕ) : G.segIdx n + 1 < B := by
  have h : G.segIdx n ≤ B - 2 := G.segIdxAux_le n (B - 2) (by omega)
  omega

lemma ValidConvexGrid.segIdx_bounds {n : ℕ} (h1 : 1 ≤ n) (h2 : n < G.gx ⟨B - 1, by omega⟩) :
    G.gx ⟨G.segIdx n, by have := G.segIdx_lt n; omega⟩ ≤ n ∧
    n < G.gx ⟨G.segIdx n + 1, G.segIdx_lt n⟩ := by
  have hspec := G.segIdxAux_spec n (B - 2) (by omega) (by rw [G.gx_zero]; exact h1)
  refine ⟨hspec.1, ?_⟩
  by_cases hlt : G.segIdxAux n (B - 2) (by omega) < B - 2
  · exact hspec.2 hlt
  · have hle := G.segIdxAux_le n (B - 2) (by omega)
    have heq : G.segIdx n = B - 2 := by unfold ValidConvexGrid.segIdx; omega
    have hidx : G.segIdx n + 1 = B - 1 := by omega
    simpa [hidx] using h2

lemma ValidConvexGrid.segIdx_mono {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂)
    (h2 : n₂ < G.gx ⟨B - 1, by omega⟩) :
    G.segIdx n₁ ≤ G.segIdx n₂ := by
  by_contra hgt
  push Not at hgt
  have hb₁ := G.segIdx_bounds h1 (lt_of_le_of_lt h12 h2)
  have hb₂ := G.segIdx_bounds (le_trans h1 h12) h2
  have hgx_le := G.gx_mono (by omega : G.segIdx n₂ + 1 ≤ G.segIdx n₁) (by have := G.segIdx_lt n₁; omega)
  omega

lemma ValidConvexGrid.segIdx_on_interval {i n : ℕ} (hi : i + 1 < B)
    (hlo : G.gx ⟨i, by omega⟩ ≤ n) (hhi : n < G.gx ⟨i + 1, hi⟩) :
    G.segIdx n = i := by
  have h1 : 1 ≤ n := le_trans (G.one_le_gx ⟨i, by omega⟩) hlo
  have h2 : n < G.gx ⟨B - 1, by omega⟩ :=
    lt_of_lt_of_le hhi (G.gx_mono (by omega) (by omega))
  have hb := G.segIdx_bounds h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgx := G.gx_mono (by omega : G.segIdx n + 1 ≤ i) (by omega)
    omega
  · have hgx := G.gx_mono (by omega : i + 1 ≤ G.segIdx n) (by have := G.segIdx_lt n; omega)
    omega

/-- Unit-step forward difference of the piecewise-linear grid extension with cubic tail `C3 * h^3`. -/
def ValidConvexGrid.stepDiff (n : ℕ) : ℚ :=
  if G.gx ⟨B - 1, by omega⟩ ≤ n then
    G.C3 * (((n : ℚ) + 1) ^ 3 - (n : ℚ) ^ 3)
  else
    G.segSlope (G.segIdx n) (G.segIdx_lt n)

/-- Piecewise-linear extension of `G` on `[1, gx[B-1]]` extended by cubic differences above `gx[B-1]`. -/
def ValidConvexGrid.eval (h : ℕ) : ℚ :=
  G.V ⟨0, by omega⟩ + ∑ n ∈ Finset.Ico 1 h, G.stepDiff n

lemma ValidConvexGrid.eval_stepDiff (n : ℕ) (hn : 1 ≤ n) :
    G.eval (n + 1) - G.eval n = G.stepDiff n := by
  unfold ValidConvexGrid.eval
  rw [show Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

/-- `G.eval` agrees identically with `G.V` at every grid node `G.gx i`. -/
theorem ValidConvexGrid.eval_at_node (i : Fin B) :
    G.eval (G.gx i) = G.V i := by
  have hind : ∀ k : ℕ, (hk : k < B) → G.eval (G.gx ⟨k, hk⟩) = G.V ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      unfold ValidConvexGrid.eval
      rw [G.gx_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : G.gx ⟨k, by omega⟩ < G.gx ⟨k + 1, hk⟩ := G.gx_strict k hk
      have hsplit : ∑ n ∈ Finset.Ico 1 (G.gx ⟨k + 1, hk⟩), G.stepDiff n =
          (∑ n ∈ Finset.Ico 1 (G.gx ⟨k, by omega⟩), G.stepDiff n) +
          ∑ n ∈ Finset.Ico (G.gx ⟨k, by omega⟩) (G.gx ⟨k + 1, hk⟩), G.stepDiff n := by
        exact (Finset.sum_Ico_consecutive G.stepDiff (G.one_le_gx ⟨k, by omega⟩) hlt.le).symm
      have hseg : ∑ n ∈ Finset.Ico (G.gx ⟨k, by omega⟩) (G.gx ⟨k + 1, hk⟩), G.stepDiff n =
          G.V ⟨k + 1, hk⟩ - G.V ⟨k, by omega⟩ := by
        have hconst : ∀ n ∈ Finset.Ico (G.gx ⟨k, by omega⟩) (G.gx ⟨k + 1, hk⟩),
            G.stepDiff n = G.segSlope k hk := by
          intro n hn
          rw [Finset.mem_Ico] at hn
          unfold ValidConvexGrid.stepDiff
          have hnot_tail : ¬ G.gx ⟨B - 1, by omega⟩ ≤ n := by
            have := G.gx_mono (by omega : k + 1 ≤ B - 1) (by omega)
            omega
          simp only [hnot_tail, ↓reduceIte]
          have hidx := G.segIdx_on_interval hk hn.1 hn.2
          simp only [hidx]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        unfold ValidConvexGrid.segSlope
        have hden : (G.gx ⟨k + 1, hk⟩ : ℚ) - (G.gx ⟨k, by omega⟩ : ℚ) ≠ 0 :=
          (sub_pos.2 (by exact_mod_cast hlt)).ne'
        have hcast : ((G.gx ⟨k + 1, hk⟩ - G.gx ⟨k, by omega⟩ : ℕ) : ℚ) =
            (G.gx ⟨k + 1, hk⟩ : ℚ) - (G.gx ⟨k, by omega⟩ : ℚ) := by
          exact_mod_cast Nat.cast_sub hlt.le
        rw [hcast]
        field_simp
      unfold ValidConvexGrid.eval at hprev ⊢
      rw [hsplit, hseg]
      linarith
  exact hind i.val i.isLt

/-- Above the last grid node `xmax = G.gx[B-1]`, `G.eval h ≤ G.C3 * h^3`. -/
theorem ValidConvexGrid.eval_le_cubic {h : ℕ} (hh : G.gx ⟨B - 1, by omega⟩ ≤ h) :
    G.eval h ≤ G.C3 * (h : ℚ) ^ 3 := by
  set xmax := G.gx ⟨B - 1, by omega⟩
  have h1 : G.eval xmax = G.V ⟨B - 1, by omega⟩ := G.eval_at_node ⟨B - 1, by omega⟩
  have hsplit : G.eval h = G.eval xmax + ∑ n ∈ Finset.Ico xmax h, G.stepDiff n := by
    unfold ValidConvexGrid.eval
    have hc := (Finset.sum_Ico_consecutive G.stepDiff (G.one_le_gx ⟨B - 1, by omega⟩) hh).symm
    rw [hc]; ring
  have htail : ∑ n ∈ Finset.Ico xmax h, G.stepDiff n =
      G.C3 * (h : ℚ) ^ 3 - G.C3 * (xmax : ℚ) ^ 3 := by
    have hconst : ∀ n ∈ Finset.Ico xmax h,
        G.stepDiff n = G.C3 * (((n : ℚ) + 1) ^ 3 - (n : ℚ) ^ 3) := by
      intro n hn
      unfold ValidConvexGrid.stepDiff
      have hle : G.gx ⟨B - 1, by omega⟩ ≤ n := (Finset.mem_Ico.1 hn).1
      simp only [hle, ↓reduceIte]
    rw [Finset.sum_congr rfl hconst]
    have hteles : ∀ m : ℕ,
        ∑ n ∈ Finset.Ico xmax (xmax + m), G.C3 * (((n : ℚ) + 1) ^ 3 - (n : ℚ) ^ 3) =
          G.C3 * ((xmax + m : ℕ) : ℚ) ^ 3 - G.C3 * (xmax : ℚ) ^ 3 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Ico xmax (xmax + (m + 1)) = insert (xmax + m) (Finset.Ico xmax (xmax + m)) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ih]
        push_cast
        ring
    have heq : h = xmax + (h - xmax) := by omega
    rw [heq]
    simpa using hteles (h - xmax)
  rw [hsplit, h1, htail]
  linarith [G.glue_val]

/-- Main convex-grid soundness theorem: `G.eval` is discretely increasing and convex on `ℕ`! -/
theorem ValidConvexGrid.eval_discreteICX : DiscreteICX G.eval where
  mono := fun n hn => by
    have hd := G.eval_stepDiff n hn
    have hnn : 0 ≤ G.stepDiff n := by
      unfold ValidConvexGrid.stepDiff
      split_ifs with htail
      · have h1 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        have hdiff : (0 : ℚ) ≤ ((n : ℚ) + 1) ^ 3 - (n : ℚ) ^ 3 := by nlinarith
        exact mul_nonneg G.C3_nonneg hdiff
      · exact G.segSlope_nonneg (G.segIdx n) (G.segIdx_lt n)
    linarith
  conv := fun n hn => by
    have h1 := G.eval_stepDiff n hn
    have h2 := G.eval_stepDiff (n + 1) (by omega)
    rw [h1, h2]
    unfold ValidConvexGrid.stepDiff
    by_cases ht1 : G.gx ⟨B - 1, by omega⟩ ≤ n
    · have ht2 : G.gx ⟨B - 1, by omega⟩ ≤ n + 1 := by omega
      simp only [ht1, ht2, ↓reduceIte]
      push_cast
      have hdiff : G.C3 * (((n : ℚ) + 2) ^ 3 - ((n : ℚ) + 1) ^ 3) -
          G.C3 * (((n : ℚ) + 1) ^ 3 - (n : ℚ) ^ 3) = G.C3 * (6 * (n : ℚ) + 6) := by ring
      have hnn : 0 ≤ G.C3 * (6 * (n : ℚ) + 6) := mul_nonneg G.C3_nonneg (by positivity)
      linarith
    · simp only [ht1, ↓reduceIte]
      by_cases ht2 : G.gx ⟨B - 1, by omega⟩ ≤ n + 1
      · simp only [ht2, ↓reduceIte]
        have hn_eq : n + 1 = G.gx ⟨B - 1, by omega⟩ := by omega
        have hslope := G.slope_mono (by have := G.segIdx_lt n; omega : G.segIdx n ≤ B - 2) (by omega)
        have hidx_eq : (⟨B - 2 + 1, by omega⟩ : Fin B) = ⟨B - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlast_le_glue : G.segSlope (B - 2) (by omega) ≤
            3 * G.C3 * ((G.gx ⟨B - 1, by omega⟩ : ℚ) ^ 2) := by
          unfold ValidConvexGrid.segSlope
          rw [hidx_eq]
          have hlt : G.gx ⟨B - 2, by omega⟩ < G.gx ⟨B - 1, by omega⟩ := by
            simpa [hidx_eq] using G.gx_strict (B - 2) (by omega)
          have hden : (0 : ℚ) < (G.gx ⟨B - 1, by omega⟩ : ℚ) - (G.gx ⟨B - 2, by omega⟩ : ℚ) :=
            sub_pos.2 (by exact_mod_cast hlt)
          rw [div_le_iff₀ hden]
          exact G.glue_slope
        have hcube_ge : 3 * G.C3 * ((G.gx ⟨B - 1, by omega⟩ : ℚ) ^ 2) ≤
            G.C3 * ((((n + 1 : ℕ) : ℚ) + 1) ^ 3 - ((n + 1 : ℕ) : ℚ) ^ 3) := by
          rw [hn_eq]
          set x : ℚ := (G.gx ⟨B - 1, by omega⟩ : ℚ)
          have hx : 0 ≤ x := Nat.cast_nonneg _
          have hdiff : (x + 1) ^ 3 - x ^ 3 - 3 * x ^ 2 = 3 * x + 1 := by ring
          nlinarith [G.C3_nonneg]
        exact le_trans hslope (le_trans hlast_le_glue hcube_ge)
      · simp only [ht2, ↓reduceIte]
        have hidx_mono := G.segIdx_mono hn (Nat.le_succ n) (by omega)
        exact G.slope_mono hidx_mono (G.segIdx_lt (n + 1))

end GridEval

/-- Multi-step backward induction over `n` prime steps. -/
theorem r2_chain_induction (n : ℕ) (L E : ℕ → ℚ)
    (hstep : ∀ i < n, L i + E (i + 1) ≤ E i) :
    (∑ i ∈ Finset.range n, L i) + E n ≤ E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have h2 := hstep n (Nat.lt_succ_self n)
    linarith

/-- Bridges a multi-step `r2_chain_induction` directly to the certificate contradiction interface. -/
theorem r2_cert_reduction_of_chain {n : ℕ} {base_loss B : ℚ} (L E : ℕ → ℚ)
    (hcov : 1 ≤ base_loss + (∑ i ∈ Finset.range n, L i) + E n)
    (hstep : ∀ i < n, L i + E (i + 1) ≤ E i)
    (hle : base_loss + E 0 ≤ B) :
    ∃ bl tl ie te : ℚ, 1 ≤ bl + tl + te ∧ tl + te ≤ ie ∧ bl + ie ≤ B :=
  ⟨base_loss, ∑ i ∈ Finset.range n, L i, E 0, E n, hcov, r2_chain_induction n L E hstep, hle⟩

end MinMod9
