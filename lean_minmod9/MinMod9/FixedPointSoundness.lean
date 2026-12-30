import MinMod9.R2Operator
import MinMod9.FixedPointCore

namespace MinMod9

-- Core primitives (`SCALE_NAT`, `SCALE_C3_NAT`, `C3_RATIO_NAT`, `ceilDivNat`,
-- `floorDivNat`, `mulUpNat`, `multLpNat`) are defined in zero-Mathlib
-- `MinMod9.FixedPointCore` so `lake exe verify_cert` executes the exact
-- same definitions proved sound below.

/-- 1. Universal Galois-connection characterization of `ceilDivNat`. -/
theorem ceilDivNat_le_iff {a d k : ℕ} (hd : 0 < d) :
    ceilDivNat a d ≤ k ↔ a ≤ k * d := by
  unfold ceilDivNat
  have h1 : (a + d - 1) / d ≤ k ↔ a + d - 1 < (k + 1) * d := by
    constructor
    · intro hle
      have hdiv : (a + d - 1) / d < k + 1 := Nat.lt_succ_of_le hle
      exact (Nat.div_lt_iff_lt_mul hd).1 hdiv
    · intro hlt
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 hlt)
  rw [h1]
  have hmul : (k + 1) * d = k * d + d := Nat.succ_mul k d
  omega

/-- 2. Exact rational soundness of `ceilDivNat`: `num / den ≤ ⌈num / den⌉`. -/
theorem ceilDivNat_spec {num den : ℕ} (hden : 0 < den) :
    (num : ℚ) / (den : ℚ) ≤ (ceilDivNat num den : ℚ) := by
  have hd_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [div_le_iff₀ hd_pos]
  have hnat : num ≤ ceilDivNat num den * den := (ceilDivNat_le_iff hden).1 le_rfl
  exact_mod_cast hnat

/-- 3. Exact rational soundness of `floorDivNat`: `⌊num / den⌋ ≤ num / den`. -/
theorem floorDivNat_spec {num den : ℕ} (hden : 0 < den) :
    (floorDivNat num den : ℚ) ≤ (num : ℚ) / (den : ℚ) := by
  unfold floorDivNat
  have hd_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [le_div_iff₀ hd_pos]
  have hnat : num / den * den ≤ num := Nat.div_mul_le_self num den
  exact_mod_cast hnat

/-- 4. Exact rational soundness of fixed-point `mulUpNat`. -/
theorem mulUpNat_spec (a b : ℕ) :
    ((a : ℚ) / (SCALE_NAT : ℚ)) * ((b : ℚ) / (SCALE_NAT : ℚ)) ≤
      (mulUpNat a b : ℚ) / (SCALE_NAT : ℚ) := by
  have hS_nat : 0 < SCALE_NAT := by unfold SCALE_NAT; positivity
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by exact_mod_cast hS_nat
  have hmul : ((a * b : ℕ) : ℚ) / (SCALE_NAT : ℚ) ≤ (mulUpNat a b : ℚ) :=
    ceilDivNat_spec hS_nat
  have heq : ((a : ℚ) / (SCALE_NAT : ℚ)) * ((b : ℚ) / (SCALE_NAT : ℚ)) =
      (((a * b : ℕ) : ℚ) / (SCALE_NAT : ℚ)) / (SCALE_NAT : ℚ) := by
    push_cast
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right hmul hS_pos.le

/-- 5. Exact equivalence of sequential `ceilDivNat` (`cert_r2_exact.cpp`) and single
division by the product (`verify_r2_exact.py` / `audit_cert_minimal.py`). -/
theorem ceilDivNat_div_eq {x p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ceilDivNat (ceilDivNat x p) q = ceilDivNat x (p * q) := by
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  apply Nat.le_antisymm
  · rw [ceilDivNat_le_iff hq, ceilDivNat_le_iff hp]
    have h := (ceilDivNat_le_iff hpq).1 (le_rfl : ceilDivNat x (p * q) ≤ ceilDivNat x (p * q))
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  · rw [ceilDivNat_le_iff hpq]
    have h1 := (ceilDivNat_le_iff hq).1
      (le_rfl : ceilDivNat (ceilDivNat x p) q ≤ ceilDivNat (ceilDivNat x p) q)
    have h2 := (ceilDivNat_le_iff hp).1 h1
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2

/-- 6. Iterated sequential division by `p` equals a single `ceilDivNat` by `p ^ k`. -/
theorem ceilDivNat_iter_eq_pow (x p k : ℕ) (hp : 0 < p) :
    (fun n => ceilDivNat n p)^[k] x = ceilDivNat x (p ^ k) := by
  induction k with
  | zero =>
    simp [ceilDivNat]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ceilDivNat_div_eq (pow_pos hp k) hp, ← pow_succ]

/-- 7. Soundness of upward-rounded fixed-point linear interpolation between grid nodes. -/
theorem interpUp_ge_linear {x0 h x1 V0 V1 : ℕ}
    (hx0 : x0 < h) (hx1 : h < x1) (hV : V0 ≤ V1) :
    (V0 : ℚ) / (SCALE_NAT : ℚ) +
      (((V1 : ℚ) / (SCALE_NAT : ℚ) - (V0 : ℚ) / (SCALE_NAT : ℚ)) /
        ((x1 : ℚ) - (x0 : ℚ))) * ((h : ℚ) - (x0 : ℚ)) ≤
    ((V0 + ceilDivNat ((V1 - V0) * (h - x0)) (x1 - x0)) : ℚ) / (SCALE_NAT : ℚ) := by
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by unfold SCALE_NAT; positivity
  have hdx_nat : 0 < x1 - x0 := Nat.sub_pos_of_lt (lt_trans hx0 hx1)
  have hceil : (((V1 - V0) * (h - x0) : ℕ) : ℚ) / ((x1 - x0 : ℕ) : ℚ) ≤
      (ceilDivNat ((V1 - V0) * (h - x0)) (x1 - x0) : ℚ) :=
    ceilDivNat_spec hdx_nat
  have hsubV : ((V1 - V0 : ℕ) : ℚ) = (V1 : ℚ) - (V0 : ℚ) := Nat.cast_sub hV
  have hsubh : ((h - x0 : ℕ) : ℚ) = (h : ℚ) - (x0 : ℚ) := Nat.cast_sub hx0.le
  have hsubx : ((x1 - x0 : ℕ) : ℚ) = (x1 : ℚ) - (x0 : ℚ) := Nat.cast_sub (lt_trans hx0 hx1).le
  have hrew :
      (V0 : ℚ) / (SCALE_NAT : ℚ) +
        (((V1 : ℚ) / (SCALE_NAT : ℚ) - (V0 : ℚ) / (SCALE_NAT : ℚ)) /
          ((x1 : ℚ) - (x0 : ℚ))) * ((h : ℚ) - (x0 : ℚ)) =
      ((V0 : ℚ) + (((V1 - V0) * (h - x0) : ℕ) : ℚ) / ((x1 - x0 : ℕ) : ℚ)) /
        (SCALE_NAT : ℚ) := by
    push_cast
    rw [hsubV, hsubh, hsubx]
    field_simp
  rw [hrew]
  have hrhs :
      ((V0 + ceilDivNat ((V1 - V0) * (h - x0)) (x1 - x0)) : ℚ) / (SCALE_NAT : ℚ) =
      ((V0 : ℚ) + (ceilDivNat ((V1 - V0) * (h - x0)) (x1 - x0) : ℚ)) / (SCALE_NAT : ℚ) := by
    push_cast
    rfl
  rw [hrhs]
  exact div_le_div_of_nonneg_right (by linarith) hS_pos.le

/-- 8. Soundness of the integer convex upper-closure step in all three verifiers. -/
theorem convexClosure_step_spec {V0 V1 Vn dx_prev dx_cur : ℕ}
    (_h01 : V0 ≤ V1) (hdp : 0 < dx_prev) :
    let V2 := max Vn (V1 + ceilDivNat ((V1 - V0) * dx_cur) dx_prev)
    Vn ≤ V2 ∧ V1 ≤ V2 ∧ (V1 - V0) * dx_cur ≤ (V2 - V1) * dx_prev := by
  intro V2
  have hle1 : Vn ≤ V2 := le_max_left _ _
  have hle_min : V1 + ceilDivNat ((V1 - V0) * dx_cur) dx_prev ≤ V2 := le_max_right _ _
  have hle2 : V1 ≤ V2 := le_trans (Nat.le_add_right _ _) hle_min
  have hceil_le : ceilDivNat ((V1 - V0) * dx_cur) dx_prev ≤ V2 - V1 := by omega
  have hconv : (V1 - V0) * dx_cur ≤ (V2 - V1) * dx_prev := (ceilDivNat_le_iff hdp).1 hceil_le
  exact ⟨hle1, hle2, hconv⟩

/-- 9. Integer boundary-value glue implies the rational `ValidConvexGrid.glue_val`. -/
theorem glue_val_of_int {V_last xmax C3_int : ℕ} (hx : 0 < xmax)
    (hreq : ceilDivNat (V_last * C3_RATIO_NAT) (xmax ^ 3) ≤ C3_int) :
    (V_last : ℚ) / (SCALE_NAT : ℚ) ≤
      ((C3_int : ℚ) / (SCALE_C3_NAT : ℚ)) * (xmax : ℚ) ^ 3 := by
  have hx3 : 0 < xmax ^ 3 := pow_pos hx 3
  have hnat : V_last * C3_RATIO_NAT ≤ C3_int * xmax ^ 3 := (ceilDivNat_le_iff hx3).1 hreq
  have hq : (V_last : ℚ) * (C3_RATIO_NAT : ℚ) ≤ (C3_int : ℚ) * (xmax : ℚ) ^ 3 := by
    exact_mod_cast hnat
  have hscale : (SCALE_C3_NAT : ℚ) = (SCALE_NAT : ℚ) * (C3_RATIO_NAT : ℚ) := by
    unfold SCALE_C3_NAT SCALE_NAT C3_RATIO_NAT; norm_num
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by unfold SCALE_NAT; positivity
  have hR_pos : (0 : ℚ) < (C3_RATIO_NAT : ℚ) := by unfold C3_RATIO_NAT; positivity
  rw [hscale, div_mul_eq_mul_div, div_le_div_iff₀ hS_pos (mul_pos hS_pos hR_pos)]
  nlinarith

/-- 10. Integer boundary-slope glue implies the rational `ValidConvexGrid.glue_slope`. -/
theorem glue_slope_of_int {V_prev V_last xmax dx_last C3_int : ℕ}
    (hV : V_prev ≤ V_last) (hx : 0 < xmax) (hdx : 0 < dx_last)
    (hreq : ceilDivNat ((V_last - V_prev) * C3_RATIO_NAT) (3 * xmax ^ 2 * dx_last) ≤ C3_int) :
    (V_last : ℚ) / (SCALE_NAT : ℚ) - (V_prev : ℚ) / (SCALE_NAT : ℚ) ≤
      3 * ((C3_int : ℚ) / (SCALE_C3_NAT : ℚ)) * (xmax : ℚ) ^ 2 * (dx_last : ℚ) := by
  have hden : 0 < 3 * xmax ^ 2 * dx_last := by positivity
  have hnat : (V_last - V_prev) * C3_RATIO_NAT ≤ C3_int * (3 * xmax ^ 2 * dx_last) :=
    (ceilDivNat_le_iff hden).1 hreq
  have hq : ((V_last : ℚ) - (V_prev : ℚ)) * (C3_RATIO_NAT : ℚ) ≤
      (C3_int : ℚ) * (3 * (xmax : ℚ) ^ 2 * (dx_last : ℚ)) := by
    have h := (Nat.cast_le (α := ℚ)).2 hnat
    push_cast at h
    rw [Nat.cast_sub hV] at h
    exact h
  have hscale : (SCALE_C3_NAT : ℚ) = (SCALE_NAT : ℚ) * (C3_RATIO_NAT : ℚ) := by
    unfold SCALE_C3_NAT SCALE_NAT C3_RATIO_NAT; norm_num
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by unfold SCALE_NAT; positivity
  have hR_pos : (0 : ℚ) < (C3_RATIO_NAT : ℚ) := by unfold C3_RATIO_NAT; positivity
  rw [← sub_div, hscale]
  rw [show 3 * ((C3_int : ℚ) / ((SCALE_NAT : ℚ) * (C3_RATIO_NAT : ℚ))) * (xmax : ℚ) ^ 2 *
      (dx_last : ℚ) = (C3_int : ℚ) * (3 * (xmax : ℚ) ^ 2 * (dx_last : ℚ)) /
      ((SCALE_NAT : ℚ) * (C3_RATIO_NAT : ℚ)) by ring]
  rw [div_le_div_iff₀ hS_pos (mul_pos hS_pos hR_pos)]
  nlinarith

/-- 11. Full bridge from integer-checked grid invariants (as enforced by `cert_r2_exact.cpp`,
`verify_r2_exact.py`, and `audit_cert_minimal.py`) to a rational `ValidConvexGrid`. -/
def intGrid_to_validConvexGrid (B : ℕ) (hB : 2 ≤ B)
    (gx : Fin B → ℕ) (V_int : Fin B → ℕ) (C3_int : ℕ)
    (hgx0 : gx ⟨0, by omega⟩ = 1)
    (hgx_strict : ∀ i : ℕ, (hi : i + 1 < B) → gx ⟨i, by omega⟩ < gx ⟨i + 1, hi⟩)
    (hV_mono : ∀ i : ℕ, (hi : i + 1 < B) → V_int ⟨i, by omega⟩ ≤ V_int ⟨i + 1, hi⟩)
    (hV_conv : ∀ i : ℕ, (hi : i + 2 < B) →
      (V_int ⟨i + 1, by omega⟩ - V_int ⟨i, by omega⟩) * (gx ⟨i + 2, hi⟩ - gx ⟨i + 1, by omega⟩) ≤
      (V_int ⟨i + 2, hi⟩ - V_int ⟨i + 1, by omega⟩) * (gx ⟨i + 1, by omega⟩ - gx ⟨i, by omega⟩))
    (hglue1 : ceilDivNat (V_int ⟨B - 1, by omega⟩ * C3_RATIO_NAT)
      (gx ⟨B - 1, by omega⟩ ^ 3) ≤ C3_int)
    (hglue2 : ceilDivNat ((V_int ⟨B - 1, by omega⟩ - V_int ⟨B - 2, by omega⟩) * C3_RATIO_NAT)
      (3 * gx ⟨B - 1, by omega⟩ ^ 2 * (gx ⟨B - 1, by omega⟩ - gx ⟨B - 2, by omega⟩)) ≤ C3_int) :
    ValidConvexGrid B hB := by
  have hgx_pos : ∀ i : Fin B, 0 < gx i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => rw [hgx0]; decide
    | succ i ih =>
      exact lt_trans (ih (by omega)) (hgx_strict i hi)
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by unfold SCALE_NAT; positivity
  have hS3_pos : (0 : ℚ) < (SCALE_C3_NAT : ℚ) := by unfold SCALE_C3_NAT; positivity
  refine
    { gx := gx
      V := fun i => (V_int i : ℚ) / (SCALE_NAT : ℚ)
      C3 := (C3_int : ℚ) / (SCALE_C3_NAT : ℚ)
      gx_zero := hgx0
      gx_strict := hgx_strict
      V_nonneg := fun i => div_nonneg (Nat.cast_nonneg _) hS_pos.le
      V_mono := fun i hi => div_le_div_of_nonneg_right (by exact_mod_cast hV_mono i hi) hS_pos.le
      V_conv := fun i hi => by
        have hq := (Nat.cast_le (α := ℚ)).2 (hV_conv i hi)
        push_cast at hq
        rw [Nat.cast_sub (hV_mono i (by omega)),
            Nat.cast_sub (hV_mono (i + 1) hi),
            Nat.cast_sub (hgx_strict (i + 1) hi).le,
            Nat.cast_sub (hgx_strict i (by omega)).le] at hq
        rw [← sub_div, ← sub_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hq hS_pos.le
      C3_nonneg := div_nonneg (Nat.cast_nonneg _) hS3_pos.le
      glue_val := glue_val_of_int (hgx_pos ⟨B - 1, by omega⟩) hglue1
      glue_slope := by
        have hidx : B - 2 + 1 = B - 1 := by omega
        have hfin : (⟨B - 2 + 1, by omega⟩ : Fin B) = ⟨B - 1, by omega⟩ := Fin.ext hidx
        have hVlast : V_int ⟨B - 2, by omega⟩ ≤ V_int ⟨B - 1, by omega⟩ := by
          have := hV_mono (B - 2) (by omega); rwa [hfin] at this
        have hgx_lt : gx ⟨B - 2, by omega⟩ < gx ⟨B - 1, by omega⟩ := by
          have := hgx_strict (B - 2) (by omega); rwa [hfin] at this
        have hdx_pos : 0 < gx ⟨B - 1, by omega⟩ - gx ⟨B - 2, by omega⟩ :=
          Nat.sub_pos_of_lt hgx_lt
        have hgs := glue_slope_of_int hVlast (hgx_pos ⟨B - 1, by omega⟩) hdx_pos hglue2
        rwa [Nat.cast_sub hgx_lt.le] at hgs }

/-- 12. Exact geometric tail constant `2197` for `e ≥ 11` in the `T_p` operator (`p ≥ 7`). -/
theorem tp_tail_2197_bound {p : ℕ} (hp : 7 ≤ p) (m : ℕ) :
    ∑ e ∈ Finset.Icc 11 (11 + m), (((p : ℚ) - 1) / (p : ℚ) ^ (e + 1)) * (((e : ℚ) + 1) ^ 3) ≤
      (2197 : ℚ) / (p : ℚ) ^ 11 := by
  set c : ℚ := 2197 / 1728
  let A : ℕ → ℚ := fun e => c * ((e : ℚ) + 1) ^ 3 / (p : ℚ) ^ e
  have hp_ge : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hstep : ∀ e : ℕ, 11 ≤ e →
      (((p : ℚ) - 1) / (p : ℚ) ^ (e + 1)) * (((e : ℚ) + 1) ^ 3) ≤ A e - A (e + 1) := by
    intro e he
    dsimp only [A]
    have hpe : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hp_pos e
    have heq : c * ((e : ℚ) + 1) ^ 3 / (p : ℚ) ^ e -
        c * (((e + 1 : ℕ) : ℚ) + 1) ^ 3 / (p : ℚ) ^ (e + 1) =
        c * ((p : ℚ) * ((e : ℚ) + 1) ^ 3 - ((e : ℚ) + 2) ^ 3) / (p : ℚ) ^ (e + 1) := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [heq, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hp_pos (e + 1)).le
    have heq12 : (12 : ℚ) ≤ (e : ℚ) + 1 := by
      have : (11 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he
      linarith
    have hcube : ((e : ℚ) + 2) ^ 3 ≤ c * ((e : ℚ) + 1) ^ 3 := by
      have hfac : c * ((e : ℚ) + 1) ^ 3 - ((e : ℚ) + 2) ^ 3 =
          (((e : ℚ) + 1) - 12) * (469 * ((e : ℚ) + 1) ^ 2 + 444 * ((e : ℚ) + 1) + 144) / 1728 := by
        dsimp only [c]; ring
      have hnn : 0 ≤ (((e : ℚ) + 1) - 12) *
          (469 * ((e : ℚ) + 1) ^ 2 + 444 * ((e : ℚ) + 1) + 144) / 1728 := by
        apply div_nonneg
        · refine mul_nonneg (by linarith) ?_
          nlinarith
        · norm_num
      rw [← hfac] at hnn
      exact sub_nonneg.1 hnn
    have hc_ge : (1 : ℚ) ≤ c := by dsimp only [c]; norm_num
    have hlin : (p : ℚ) - 1 ≤ c * ((p : ℚ) - c) := by dsimp only [c]; nlinarith
    have he3_nn : 0 ≤ ((e : ℚ) + 1) ^ 3 := by positivity
    nlinarith
  have hteles : ∀ n : ℕ,
      ∑ e ∈ Finset.Icc 11 (11 + n), (((p : ℚ) - 1) / (p : ℚ) ^ (e + 1)) * (((e : ℚ) + 1) ^ 3) ≤
        A 11 - A (12 + n) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hstep 11 le_rfl
    | succ n ih =>
      rw [show Finset.Icc 11 (11 + (n + 1)) = insert (11 + (n + 1)) (Finset.Icc 11 (11 + n)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hst := hstep (11 + (n + 1)) (by omega)
      have hA1 : A (11 + (n + 1)) = A (12 + n) := by congr 1; omega
      have hA2 : A (11 + (n + 1) + 1) = A (12 + (n + 1)) := by congr 1; omega
      rw [hA1, hA2] at hst
      linarith
  have h1 := hteles m
  have hA11 : A 11 = (2197 : ℚ) / (p : ℚ) ^ 11 := by
    dsimp only [A, c]; norm_num
  have hAnn : 0 ≤ A (12 + m) := by dsimp only [A, c]; positivity
  linarith

/-- 13. Fixed-point integer soundness of Xiang `θ`-splitting at each `T_p` node. -/
theorem xiang_theta_int_sound {lp vh dv θ_real kap gc : ℚ}
    {lp_int vh_int dv_int th_int kap_int gc_int : ℕ}
    (hlp : lp ≤ (lp_int : ℚ) / (SCALE_NAT : ℚ))
    (hvh : vh ≤ (vh_int : ℚ) / (SCALE_NAT : ℚ))
    (hdv : dv ≤ (dv_int : ℚ) / (SCALE_NAT : ℚ))
    (hkap : kap ≤ (kap_int : ℚ) / (SCALE_NAT : ℚ))
    (hgc : gc ≤ (gc_int : ℚ) / (SCALE_NAT : ℚ))
    (hkap_gc : kap_int ≤ gc_int)
    (hθ_le : θ_real ≤ dv)
    (hθ_nonneg : 0 ≤ θ_real)
    (hth_le_θ : (th_int : ℚ) / (SCALE_NAT : ℚ) ≤ θ_real)
    (hth_le_dv : th_int ≤ dv_int) :
    lp + vh + θ_real * kap + (dv - θ_real) * gc ≤
      ((lp_int + vh_int +
        ceilDivNat (th_int * kap_int + (dv_int - th_int) * gc_int) SCALE_NAT) : ℚ) /
        (SCALE_NAT : ℚ) := by
  have hS_nat : 0 < SCALE_NAT := by unfold SCALE_NAT; positivity
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by exact_mod_cast hS_nat
  have h1 : θ_real * kap + (dv - θ_real) * gc ≤
      θ_real * ((kap_int : ℚ) / SCALE_NAT) + (dv - θ_real) * ((gc_int : ℚ) / SCALE_NAT) := by
    nlinarith
  have h2 : θ_real * ((kap_int : ℚ) / SCALE_NAT) + (dv - θ_real) * ((gc_int : ℚ) / SCALE_NAT) ≤
      θ_real * ((kap_int : ℚ) / SCALE_NAT) +
        ((dv_int : ℚ) / SCALE_NAT - θ_real) * ((gc_int : ℚ) / SCALE_NAT) := by
    have hgc_nn : (0 : ℚ) ≤ (gc_int : ℚ) / SCALE_NAT := by positivity
    nlinarith
  have hkap_gc_q : (kap_int : ℚ) / SCALE_NAT ≤ (gc_int : ℚ) / SCALE_NAT :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkap_gc) hS_pos.le
  have h3 : θ_real * ((kap_int : ℚ) / SCALE_NAT) +
        ((dv_int : ℚ) / SCALE_NAT - θ_real) * ((gc_int : ℚ) / SCALE_NAT) ≤
      ((th_int : ℚ) / SCALE_NAT) * ((kap_int : ℚ) / SCALE_NAT) +
        ((dv_int : ℚ) / SCALE_NAT - (th_int : ℚ) / SCALE_NAT) * ((gc_int : ℚ) / SCALE_NAT) :=
    xiang_theta_anti hth_le_θ hkap_gc_q
  have hrew :
      ((th_int : ℚ) / SCALE_NAT) * ((kap_int : ℚ) / SCALE_NAT) +
        ((dv_int : ℚ) / SCALE_NAT - (th_int : ℚ) / SCALE_NAT) * ((gc_int : ℚ) / SCALE_NAT) =
      (((th_int * kap_int + (dv_int - th_int) * gc_int : ℕ) : ℚ) / SCALE_NAT) / SCALE_NAT := by
    push_cast
    rw [Nat.cast_sub hth_le_dv]
    field_simp
  have hceil :
      (((th_int * kap_int + (dv_int - th_int) * gc_int : ℕ) : ℚ) / SCALE_NAT) ≤
        (ceilDivNat (th_int * kap_int + (dv_int - th_int) * gc_int) SCALE_NAT : ℚ) :=
    ceilDivNat_spec hS_nat
  have h4 : (((th_int * kap_int + (dv_int - th_int) * gc_int : ℕ) : ℚ) / SCALE_NAT) / SCALE_NAT ≤
      (ceilDivNat (th_int * kap_int + (dv_int - th_int) * gc_int) SCALE_NAT : ℚ) / SCALE_NAT :=
    div_le_div_of_nonneg_right hceil hS_pos.le
  have hrhs :
      ((lp_int + vh_int +
        ceilDivNat (th_int * kap_int + (dv_int - th_int) * gc_int) SCALE_NAT) : ℚ) / SCALE_NAT =
      (lp_int : ℚ) / SCALE_NAT + (vh_int : ℚ) / SCALE_NAT +
        (ceilDivNat (th_int * kap_int + (dv_int - th_int) * gc_int) SCALE_NAT : ℚ) / SCALE_NAT := by
    push_cast
    field_simp
  rw [hrhs]
  linarith [h1, h2, h3, hrew, h4, hlp, hvh]

/-- 15. Exact equality (zero rounding error) for `multLpNat` (defined in `FixedPointCore.lean`). -/
theorem multLpNat_spec (v0 : ℕ) :
    max (0 : ℚ) (1 - (v0 : ℚ) / (SCALE_NAT : ℚ)) = (multLpNat v0 : ℚ) / (SCALE_NAT : ℚ) := by
  have hS_nat : 0 < SCALE_NAT := by unfold SCALE_NAT; positivity
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by exact_mod_cast hS_nat
  unfold multLpNat
  by_cases hlt : v0 < SCALE_NAT
  · simp only [hlt, ↓reduceIte]
    have hq : (v0 : ℚ) / (SCALE_NAT : ℚ) ≤ 1 := by
      rw [div_le_one hS_pos]
      exact_mod_cast hlt.le
    rw [max_eq_right (by linarith), Nat.cast_sub hlt.le]
    field_simp
  · simp only [hlt, ↓reduceIte]
    have hge : SCALE_NAT ≤ v0 := Nat.le_of_not_lt hlt
    have hq : 1 ≤ (v0 : ℚ) / (SCALE_NAT : ℚ) := by
      rw [one_le_div hS_pos]
      exact_mod_cast hge
    rw [max_eq_left (by linarith)]
    simp

/-- 16. Fixed-point integer soundness of Xiang `θ`-splitting combined with the
exact mass-conservation discount factor `max(0, 1 - V_next(1))`. -/
theorem xiang_theta_mass_int_sound {lp vh dv θ_real kap gc : ℚ}
    {lp_int v0_int vh_int dv_int th_int kap_int gc_int : ℕ}
    (hlp0 : 0 ≤ lp)
    (hlp : lp ≤ (lp_int : ℚ) / (SCALE_NAT : ℚ))
    (hvh : vh ≤ (vh_int : ℚ) / (SCALE_NAT : ℚ))
    (hdv : dv ≤ (dv_int : ℚ) / (SCALE_NAT : ℚ))
    (hkap : kap ≤ (kap_int : ℚ) / (SCALE_NAT : ℚ))
    (hgc : gc ≤ (gc_int : ℚ) / (SCALE_NAT : ℚ))
    (hkap_gc : kap_int ≤ gc_int)
    (hθ_le : θ_real ≤ dv)
    (hθ_nonneg : 0 ≤ θ_real)
    (hth_le_θ : (th_int : ℚ) / (SCALE_NAT : ℚ) ≤ θ_real)
    (hth_le_dv : th_int ≤ dv_int) :
    lp * max 0 (1 - (v0_int : ℚ) / (SCALE_NAT : ℚ)) + vh + θ_real * kap + (dv - θ_real) * gc ≤
      ((mulUpNat lp_int (multLpNat v0_int) + vh_int +
        ceilDivNat (th_int * kap_int + (dv_int - th_int) * gc_int) SCALE_NAT) : ℚ) /
        (SCALE_NAT : ℚ) := by
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by unfold SCALE_NAT; positivity
  have hmult_eq := multLpNat_spec v0_int
  have hlp_disc : lp * max 0 (1 - (v0_int : ℚ) / (SCALE_NAT : ℚ)) ≤
      (mulUpNat lp_int (multLpNat v0_int) : ℚ) / (SCALE_NAT : ℚ) := by
    rw [hmult_eq]
    have h1 : lp * ((multLpNat v0_int : ℚ) / (SCALE_NAT : ℚ)) ≤
        ((lp_int : ℚ) / (SCALE_NAT : ℚ)) * ((multLpNat v0_int : ℚ) / (SCALE_NAT : ℚ)) :=
      mul_le_mul_of_nonneg_right hlp (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
    exact le_trans h1 (mulUpNat_spec lp_int (multLpNat v0_int))
  have hbase := xiang_theta_int_sound hlp_disc hvh hdv hkap hgc hkap_gc hθ_le hθ_nonneg
    hth_le_θ hth_le_dv
  have _ := hlp0
  exact hbase

/-- 17. Fixed-point integer soundness of the discounted `C3` tail growth term
`ceil_div(cn * mult_lp * C3_RATIO, cd * qm1 * xmax2)` at scale `SCALE_C3_NAT = 10^18`. -/
theorem c3_mass_step_int_sound {cn cd mult_lp qm1 xmax2 : ℕ}
    (hcd : 0 < cd) (hqm1 : 0 < qm1) (hxmax2 : 0 < xmax2) :
    ((cn : ℚ) / (cd : ℚ)) * ((mult_lp : ℚ) / (SCALE_NAT : ℚ)) / ((qm1 : ℚ) * (xmax2 : ℚ)) ≤
      (ceilDivNat (cn * mult_lp * C3_RATIO_NAT) (cd * qm1 * xmax2) : ℚ) / (SCALE_C3_NAT : ℚ) := by
  have hden_nat : 0 < cd * qm1 * xmax2 := Nat.mul_pos (Nat.mul_pos hcd hqm1) hxmax2
  have hceil : (((cn * mult_lp * C3_RATIO_NAT : ℕ) : ℚ) / ((cd * qm1 * xmax2 : ℕ) : ℚ)) ≤
      (ceilDivNat (cn * mult_lp * C3_RATIO_NAT) (cd * qm1 * xmax2) : ℚ) :=
    ceilDivNat_spec hden_nat
  have hscale : (SCALE_C3_NAT : ℚ) = (SCALE_NAT : ℚ) * (C3_RATIO_NAT : ℚ) := by
    unfold SCALE_C3_NAT SCALE_NAT C3_RATIO_NAT; norm_num
  have hS3_pos : (0 : ℚ) < (SCALE_C3_NAT : ℚ) := by unfold SCALE_C3_NAT; positivity
  have hS_pos : (0 : ℚ) < (SCALE_NAT : ℚ) := by unfold SCALE_NAT; positivity
  have hR_pos : (0 : ℚ) < (C3_RATIO_NAT : ℚ) := by unfold C3_RATIO_NAT; positivity
  have hrew : ((cn : ℚ) / (cd : ℚ)) * ((mult_lp : ℚ) / (SCALE_NAT : ℚ)) /
        ((qm1 : ℚ) * (xmax2 : ℚ)) =
      (((cn * mult_lp * C3_RATIO_NAT : ℕ) : ℚ) / ((cd * qm1 * xmax2 : ℕ) : ℚ)) /
        (SCALE_C3_NAT : ℚ) := by
    rw [hscale]
    push_cast
    have hcd_ne : (cd : ℚ) ≠ 0 := by exact_mod_cast hcd.ne'
    have hq_ne : (qm1 : ℚ) ≠ 0 := by exact_mod_cast hqm1.ne'
    have hx_ne : (xmax2 : ℚ) ≠ 0 := by exact_mod_cast hxmax2.ne'
    have hS_ne : (SCALE_NAT : ℚ) ≠ 0 := hS_pos.ne'
    have hR_ne : (C3_RATIO_NAT : ℚ) ≠ 0 := hR_pos.ne'
    field_simp
  rw [hrew]
  exact div_le_div_of_nonneg_right hceil hS3_pos.le

/-- 18. Mod-9 unit symmetry reduction justifying checking only `r_4 ∈ {1, 3}` in Case 2b / 15b. -/
theorem mod9_unit_orbit_reduction :
    let units9 : Finset (ZMod 9) := {1, 2, 4, 5, 7, 8}
    (∀ u ∈ units9, ∃ v ∈ units9, u * v = 1) ∧
    (∀ u ∈ units9, ∀ x y : ZMod 9, (x.val % 3 = y.val % 3) ↔ ((u * x).val % 3 = (u * y).val % 3)) ∧
    (∀ r : ZMod 9, r ≠ 0 → ∃ u ∈ units9, u * r = 1 ∨ u * r = 3) := by
  decide

end MinMod9
