import Mathlib

namespace MinMod9

/-- A function `Φ : ℕ → ℚ` is discretely non-decreasing and convex on `ℕ` (from `1`). -/
structure DiscreteICX (Φ : ℕ → ℚ) : Prop where
  mono : ∀ n, 1 ≤ n → Φ n ≤ Φ (n + 1)
  conv : ∀ n, 1 ≤ n → Φ (n + 1) - Φ n ≤ Φ (n + 2) - Φ (n + 1)

lemma DiscreteICX.diff_mono {Φ : ℕ → ℚ} (h : DiscreteICX Φ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    Φ (a + 1) - Φ a ≤ Φ (b + 1) - Φ b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans ih (h.conv m (le_trans ha hm))

lemma DiscreteICX.val_mono {Φ : ℕ → ℚ} (h : DiscreteICX Φ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    Φ a ≤ Φ b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans ih (h.mono m (le_trans ha hm))

/-- Key deterministic 3-line telescoping inequality for indicator sums!
For any `b : ℕ` (`1 ≤ b`), any discrete ICX `Φ : ℕ → ℚ`, and any `y : Fin m → Bool`:
  `Φ (b + count y) - Φ b ≤ ∑ k : Fin m, if y k then (Φ (b + k.val + 1) - Φ (b + k.val)) else 0`.

Proof by induction on `m`:
- Base `m = 0`: both sides are `0`.
- Step `m + 1`: let `s = count (init y)`.
  - If `y (last) = false`: LHS = RHS unchanged, and the last summand is `0`.
  - If `y (last) = true`: `s ≤ m`, so by discrete convexity `Φ (b + s + 1) - Φ (b + s) ≤ Φ (b + m + 1) - Φ (b + m)`. -/
lemma discrete_icx_indicator_sum {Φ : ℕ → ℚ} (hΦ : DiscreteICX Φ) {b : ℕ} (hb : 1 ≤ b) :
    ∀ {m : ℕ} (y : Fin m → Bool),
      Φ (b + (Finset.univ.filter fun k : Fin m => y k = true).card) - Φ b ≤
        ∑ k : Fin m, if y k = true then (Φ (b + k.val + 1) - Φ (b + k.val)) else 0
  | 0, _ => by simp
  | m + 1, y => by
    let y' : Fin m → Bool := fun k => y k.castSucc
    have ih := discrete_icx_indicator_sum hΦ hb y'
    have hsplit_sum :
        (∑ k : Fin (m + 1), if y k = true then (Φ (b + k.val + 1) - Φ (b + k.val)) else 0) =
        (∑ k : Fin m, if y' k = true then (Φ (b + k.val + 1) - Φ (b + k.val)) else 0) +
        (if y (Fin.last m) = true then (Φ (b + m + 1) - Φ (b + m)) else 0) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    set s := (Finset.univ.filter fun k : Fin m => y' k = true).card
    have hs_le : s ≤ m := by
      calc s ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    have hcard : (Finset.univ.filter fun k : Fin (m + 1) => y k = true).card =
        s + (if y (Fin.last m) = true then 1 else 0) := by
      simp only [Finset.card_filter, s]
      rw [Fin.sum_univ_castSucc]
    rw [hsplit_sum, hcard]
    cases hlast : y (Fin.last m)
    · simpa [hlast] using ih
    · simp only [↓reduceIte]
      have hstep : Φ (b + s + 1) - Φ (b + s) ≤ Φ (b + m + 1) - Φ (b + m) :=
        hΦ.diff_mono (by omega) (by omega)
      have heq_add : b + (s + 1) = b + s + 1 := by omega
      rw [heq_add]
      linarith

/-- Finite comonotonic expectation bound (the exact 3-line Hardy–Littlewood replacement!):
For any finite space `Ω`, any non-negative weights `μ : Ω → ℚ`, any events `E : Fin m → Ω → Bool`
with `∑ x, (if E k x then μ x else 0) ≤ p k`, any `b ≥ 1`, and any discrete ICX `Φ`:
  `∑ x, μ x * Φ (b + #{k | E k x}) ≤ (∑ x, μ x) * Φ b + ∑ k : Fin m, p k * (Φ (b + k + 1) - Φ (b + k))`. -/
theorem sum_indicator_icx_bound {Ω : Type*} [Fintype Ω] {m : ℕ}
    (μ : Ω → ℚ) (hμ : ∀ x, 0 ≤ μ x)
    (E : Fin m → Ω → Bool)
    (p : Fin m → ℚ)
    (hp : ∀ k : Fin m, (∑ x : Ω, if E k x = true then μ x else 0) ≤ p k)
    {Φ : ℕ → ℚ} (hΦ : DiscreteICX Φ) {b : ℕ} (hb : 1 ≤ b) :
    ∑ x : Ω, μ x * Φ (b + (Finset.univ.filter fun k : Fin m => E k x = true).card) ≤
      (∑ x : Ω, μ x) * Φ b + ∑ k : Fin m, p k * (Φ (b + k.val + 1) - Φ (b + k.val)) := by
  have h1 : ∑ x : Ω, μ x * (Φ (b + (Finset.univ.filter fun k : Fin m => E k x = true).card) - Φ b) ≤
      ∑ x : Ω, μ x * ∑ k : Fin m, if E k x = true then (Φ (b + k.val + 1) - Φ (b + k.val)) else 0 :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (discrete_icx_indicator_sum hΦ hb (fun k => E k x)) (hμ x)
  have h2 : ∑ x : Ω, μ x * (Φ (b + (Finset.univ.filter fun k : Fin m => E k x = true).card) - Φ b) =
      (∑ x : Ω, μ x * Φ (b + (Finset.univ.filter fun k : Fin m => E k x = true).card)) -
      (∑ x : Ω, μ x) * Φ b := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h3 : (∑ x : Ω, μ x * ∑ k : Fin m, if E k x = true then (Φ (b + k.val + 1) - Φ (b + k.val)) else 0) =
      ∑ k : Fin m, (∑ x : Ω, if E k x = true then μ x else 0) * (Φ (b + k.val + 1) - Φ (b + k.val)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hk : E k x = true <;> simp [hk]
  have h4 : ∑ k : Fin m, (∑ x : Ω, if E k x = true then μ x else 0) * (Φ (b + k.val + 1) - Φ (b + k.val)) ≤
      ∑ k : Fin m, p k * (Φ (b + k.val + 1) - Φ (b + k.val)) := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hp k) ?_
    have := hΦ.mono (b + k.val) (by omega)
    linarith
  linarith

/-- Corollary with multiplicative scaling `h ≥ 1`:
`Φ_h(n) := Φ (h * n)` is discretely ICX whenever `Φ` is discretely ICX! -/
lemma DiscreteICX.comp_mul_left {Φ : ℕ → ℚ} (hΦ : DiscreteICX Φ) {h : ℕ} (hh : 1 ≤ h) :
    DiscreteICX (fun n => Φ (h * n)) where
  mono := fun n hn => hΦ.val_mono (by nlinarith) (by nlinarith)
  conv := fun n hn => by
    have hsum_eq : ∀ (a k : ℕ),
        Φ (a + k) - Φ a = ∑ j ∈ Finset.range k, (Φ (a + j + 1) - Φ (a + j)) := by
      intro a k
      induction k with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ]
        have : a + (d + 1) = a + d + 1 := by omega
        rw [this]
        linarith
    have h1 : h * (n + 1) = h * n + h := by ring
    have h2 : h * (n + 2) = h * (n + 1) + h := by ring
    rw [h2, h1, hsum_eq (h * n) h, hsum_eq (h * n + h) h]
    refine Finset.sum_le_sum fun j _ => ?_
    exact hΦ.diff_mono (by nlinarith) (by omega)

/-- Partition-free convex-order theorem for a finite family of branches `B`:
For any partition assigning each level `t ∈ Fin m` to a branch `r t ∈ B`,
the sum of weighted increments is bounded by taking `max_{r ∈ B}` independently at each `t`! -/
theorem partition_free_icx_bound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] {m : ℕ}
    (w : ι → ℚ) (hw : ∀ r, 0 ≤ w r)
    (g : ι → ℚ) (hg : ∀ r, 0 ≤ g r)
    (b : ι → ℕ) (hb : ∀ r, 1 ≤ b r)
    (μ : ι → Ω → ℚ) (hμ : ∀ r x, 0 ≤ μ r x) (hμ1 : ∀ r, ∑ x : Ω, μ r x = 1)
    (assign : Fin m → ι)
    (E : Fin m → Ω → Bool)
    (p : Fin m → ℚ) (hp_nn : ∀ t, 0 ≤ p t)
    (hE : ∀ t : Fin m,
      (∑ x : Ω, if E t x = true then μ (assign t) x else 0) ≤ g (assign t) * p t)
    {Φ : ℕ → ℚ} (hΦ : DiscreteICX Φ) (hne : (Finset.univ : Finset ι).Nonempty) :
    ∑ r : ι, w r * ∑ x : Ω, μ r x *
      Φ (b r + (Finset.univ.filter fun t : Fin m => assign t = r ∧ E t x = true).card) ≤
    ∑ r : ι, w r * Φ (b r) +
      ∑ t : Fin m, p t *
        Finset.sup' Finset.univ hne
          (fun r => w r * g r * (Φ (b r + t.val + 1) - Φ (b r + t.val))) := by
  have hbranch : ∀ r : ι,
      ∑ x : Ω, μ r x *
        Φ (b r + (Finset.univ.filter fun t : Fin m => assign t = r ∧ E t x = true).card) ≤
      Φ (b r) +
        ∑ t : Fin m, if assign t = r then
          g r * p t * (Φ (b r + t.val + 1) - Φ (b r + t.val))
        else 0 := by
    intro r
    let S : List (Fin m) := (Finset.univ.filter fun t : Fin m => assign t = r).sort (· ≤ ·)
    have hnodup : S.Nodup := Finset.sort_nodup _ (· ≤ ·)
    have hle_pw : S.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
    have hsorted : S.Pairwise (· < ·) := by
      have hnd_pw : S.Pairwise (· ≠ ·) := hnodup
      rw [List.pairwise_iff_getElem] at hle_pw hnd_pw ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hle_pw i j hi hj hij) (hnd_pw i j hi hj hij)
    let len := S.length
    have hlen_le : ∀ j : ℕ, (hj : j < len) → j ≤ (S[j]'hj).val := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hj
        have hk : k < len := Nat.lt_of_succ_lt hj
        have hlt : S[k]'hk < S[k + 1]'hj :=
          (List.pairwise_iff_getElem.1 hsorted) k (k + 1) hk hj (Nat.lt_succ_self k)
        have hprev := ih hk
        have hlt_nat : (S[k]'hk).val < (S[k + 1]'hj).val := hlt
        omega
    let E' : Fin len → Ω → Bool := fun j x => E (S[j.val]'j.isLt) x
    let p' : Fin len → ℚ := fun j => g r * p (S[j.val]'j.isLt)
    have hp' : ∀ j : Fin len, (∑ x : Ω, if E' j x = true then μ r x else 0) ≤ p' j := by
      intro j
      have hmem : S[j.val]'j.isLt ∈ Finset.univ.filter (fun t : Fin m => assign t = r) :=
        (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
      have hass : assign (S[j.val]'j.isLt) = r := (Finset.mem_filter.1 hmem).2
      simpa [E', p', hass] using hE (S[j.val]'j.isLt)
    have hcard_eq : ∀ x : Ω,
        (Finset.univ.filter fun t : Fin m => assign t = r ∧ E t x = true).card =
        (Finset.univ.filter fun j : Fin len => E' j x = true).card := by
      intro x
      refine Finset.card_bij (fun t ht =>
        ⟨S.idxOf t, List.idxOf_lt_length_of_mem
          ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩))⟩)
        ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E']
        have hmemS : t ∈ S := (Finset.mem_sort (· ≤ ·)).2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩)
        simpa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hmemS)] using (Finset.mem_filter.1 ht).2.2
      · intro t1 ht1 t2 ht2 heq
        have h1 : t1 ∈ S := (Finset.mem_sort (· ≤ ·)).2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht1).2.1⟩)
        have h2 : t2 ∈ S := (Finset.mem_sort (· ≤ ·)).2
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht2).2.1⟩)
        have hidx : S.idxOf t1 = S.idxOf t2 := congrArg Fin.val heq
        calc t1 = S[S.idxOf t1]'(List.idxOf_lt_length_of_mem h1) := (List.getElem_idxOf _).symm
          _ = S[S.idxOf t2]'(List.idxOf_lt_length_of_mem h2) := by congr 1
          _ = t2 := List.getElem_idxOf _
      · intro j hj
        refine ⟨S[j.val]'j.isLt, ?_, ?_⟩
        · have hmem : S[j.val]'j.isLt ∈ Finset.univ.filter (fun t : Fin m => assign t = r) :=
            (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hmem).2, (Finset.mem_filter.1 hj).2⟩
        · exact Fin.ext (hnodup.idxOf_getElem j.val j.isLt)
    have hbound_r := sum_indicator_icx_bound (μ r) (hμ r) E' p' hp' hΦ (hb r)
    rw [hμ1 r, one_mul] at hbound_r
    have hlhs : ∑ x : Ω, μ r x *
        Φ (b r + (Finset.univ.filter fun t : Fin m => assign t = r ∧ E t x = true).card) =
        ∑ x : Ω, μ r x * Φ (b r + (Finset.univ.filter fun j : Fin len => E' j x = true).card) :=
      Finset.sum_congr rfl fun x _ => by rw [hcard_eq x]
    rw [hlhs]
    refine le_trans hbound_r ?_
    have hstep1 : ∑ j : Fin len, p' j * (Φ (b r + j.val + 1) - Φ (b r + j.val)) ≤
        ∑ j : Fin len, g r * p (S[j.val]'j.isLt) *
          (Φ (b r + (S[j.val]'j.isLt).val + 1) - Φ (b r + (S[j.val]'j.isLt).val)) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hg r) (hp_nn _))
      exact hΦ.diff_mono (by have := hb r; omega) (by have := hlen_le j.val j.isLt; omega)
    have hsum_eq : ∑ j : Fin len, g r * p (S[j.val]'j.isLt) *
          (Φ (b r + (S[j.val]'j.isLt).val + 1) - Φ (b r + (S[j.val]'j.isLt).val)) =
        ∑ t : Fin m, if assign t = r then g r * p t * (Φ (b r + t.val + 1) - Φ (b r + t.val)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => S[j.val]'j.isLt) ?_ ?_ ?_ ?_
      · intro j _; exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
      · intro j1 _ j2 _ heq
        exact Fin.ext (by
          have h1 := hnodup.idxOf_getElem j1.val j1.isLt
          have h2 := hnodup.idxOf_getElem j2.val j2.isLt
          rw [← h1, heq, h2])
      · intro t ht
        have hmemS : t ∈ S := (Finset.mem_sort (· ≤ ·)).2 ht
        exact ⟨⟨S.idxOf t, List.idxOf_lt_length_of_mem hmemS⟩, Finset.mem_univ _, List.getElem_idxOf _⟩
      · intro _ _; rfl
    linarith
  have h1 : ∑ r : ι, w r * ∑ x : Ω, μ r x *
        Φ (b r + (Finset.univ.filter fun t : Fin m => assign t = r ∧ E t x = true).card) ≤
      ∑ r : ι, w r * (Φ (b r) + ∑ t : Fin m, if assign t = r then
          g r * p t * (Φ (b r + t.val + 1) - Φ (b r + t.val)) else 0) :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbranch r) (hw r)
  have h2 : ∑ r : ι, w r * (Φ (b r) + ∑ t : Fin m, if assign t = r then
          g r * p t * (Φ (b r + t.val + 1) - Φ (b r + t.val)) else 0) =
      ∑ r : ι, w r * Φ (b r) +
        ∑ t : Fin m, p t * (w (assign t) * g (assign t) *
          (Φ (b (assign t) + t.val + 1) - Φ (b (assign t) + t.val))) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq_ite : ∀ r : ι,
        w r * (if assign t = r then g r * p t * (Φ (b r + t.val + 1) - Φ (b r + t.val)) else 0) =
        if r = assign t then p t * (w r * g r * (Φ (b r + t.val + 1) - Φ (b r + t.val))) else 0 := by
      intro r
      by_cases hr : assign t = r
      · subst hr; simp; ring
      · have hr' : r ≠ assign t := Ne.symm hr
        simp [hr, hr']
    simp_rw [heq_ite]
    simp
  have h3 : ∑ t : Fin m, p t * (w (assign t) * g (assign t) *
        (Φ (b (assign t) + t.val + 1) - Φ (b (assign t) + t.val))) ≤
      ∑ t : Fin m, p t * Finset.sup' Finset.univ hne
        (fun r => w r * g r * (Φ (b r + t.val + 1) - Φ (b r + t.val))) :=
    Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun r => w r * g r * (Φ (b r + t.val + 1) - Φ (b r + t.val)))
          (Finset.mem_univ (assign t)))
        (hp_nn t)
  linarith

/-- Deterministic 3-line weighted-indicator convex bound for `u ↦ max 0 (u - d)`.
Justifies the zero-nesting `ConvexOrder L_7` bound over denominator `294` with arbitrary
non-negative weights `c : Fin m → ℚ`! -/
lemma weighted_max_sub_indicator_sum (b d : ℚ) :
    ∀ {m : ℕ} (c : Fin m → ℚ) (_hc : ∀ k, 0 ≤ c k) (y : Fin m → Bool),
      let pref : ℕ → ℚ := fun j => b + ∑ k : Fin m, if k.val < j then c k else 0
      max (0 : ℚ) (b + (∑ k : Fin m, if y k = true then c k else 0) - d) - max 0 (b - d) ≤
        ∑ k : Fin m, if y k = true then
          (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d))
        else 0
  | 0, _, _, _ => by simp
  | m + 1, c, hc, y => by
    let c' : Fin m → ℚ := fun k => c k.castSucc
    let y' : Fin m → Bool := fun k => y k.castSucc
    have hc' : ∀ k, 0 ≤ c' k := fun k => hc k.castSucc
    have ih := weighted_max_sub_indicator_sum b d c' hc' y'
    have hpref_cast : ∀ j : ℕ, j ≤ m →
        (b + ∑ k : Fin (m + 1), if k.val < j then c k else 0) =
        (b + ∑ k : Fin m, if k.val < j then c' k else 0) := by
      intro j hj
      congr 1
      rw [Fin.sum_univ_castSucc]
      have hnot : ¬ m < j := by omega
      simp [hnot, c']
    have hpref_succ :
        (b + ∑ k : Fin (m + 1), if k.val < m + 1 then c k else 0) =
        (b + ∑ k : Fin m, if k.val < m then c' k else 0) + c (Fin.last m) := by
      rw [Fin.sum_univ_castSucc]
      have hcongr : (∑ k : Fin m, if k.castSucc.val < m + 1 then c k.castSucc else 0) =
          ∑ k : Fin m, if k.val < m then c' k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : k.val < m := k.isLt
        simp [h1, c']
      rw [hcongr]
      simp
      ring
    have hsum_y :
        (∑ k : Fin (m + 1), if y k = true then c k else 0) =
        (∑ k : Fin m, if y' k = true then c' k else 0) +
        (if y (Fin.last m) = true then c (Fin.last m) else 0) := by
      rw [Fin.sum_univ_castSucc]
    have hsum_rhs :
        (∑ k : Fin (m + 1), if y k = true then
          (max (0 : ℚ) (b + (∑ i : Fin (m + 1), if i.val < k.val + 1 then c i else 0) - d) -
           max (0 : ℚ) (b + (∑ i : Fin (m + 1), if i.val < k.val then c i else 0) - d))
        else 0) =
        (∑ k : Fin m, if y' k = true then
          (max (0 : ℚ) (b + (∑ i : Fin m, if i.val < k.val + 1 then c' i else 0) - d) -
           max (0 : ℚ) (b + (∑ i : Fin m, if i.val < k.val then c' i else 0) - d))
        else 0) +
        (if y (Fin.last m) = true then
          (max (0 : ℚ) (b + (∑ i : Fin (m + 1), if i.val < m + 1 then c i else 0) - d) -
           max (0 : ℚ) (b + (∑ i : Fin (m + 1), if i.val < m then c i else 0) - d))
        else 0) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : k.val + 1 ≤ m := by omega
      have hk0 : k.val ≤ m := by omega
      simp only [y', Fin.val_castSucc]
      rw [hpref_cast (k.val + 1) hk1, hpref_cast k.val hk0]
    dsimp only at ih ⊢
    rw [hsum_y, hsum_rhs]
    cases hlast : y (Fin.last m)
    · simpa [hlast] using ih
    · simp only [↓reduceIte]
      set s := ∑ k : Fin m, if y' k = true then c' k else 0
      set sm := ∑ k : Fin m, if k.val < m then c' k else 0
      set cm := c (Fin.last m)
      have hs_le : s ≤ sm := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hklt : k.val < m := k.isLt
        simp only [hklt, ↓reduceIte]
        by_cases hyk : y' k = true <;> simp [hyk, hc' k]
      have hcm : 0 ≤ cm := hc (Fin.last m)
      have hpref_m : b + ∑ i : Fin (m + 1), (if i.val < m then c i else 0) = b + sm :=
        hpref_cast m le_rfl
      rw [hpref_succ, hpref_m]
      -- Monotonicity of increments of `u ↦ max 0 (u - d)` for `cm ≥ 0` and `b + s ≤ b + sm`:
      have hinc : max (0 : ℚ) (b + s + cm - d) - max 0 (b + s - d) ≤
          max 0 (b + sm + cm - d) - max 0 (b + sm - d) := by
        by_cases h1 : b + s - d ≤ 0
        · rw [max_eq_left h1]
          by_cases h2 : b + s + cm - d ≤ 0
          · rw [max_eq_left h2, sub_self]
            have : max (0 : ℚ) (b + sm - d) ≤ max 0 (b + sm + cm - d) :=
              max_le_max_left 0 (by linarith)
            linarith
          · rw [max_eq_right (by linarith : 0 ≤ b + s + cm - d)]
            have ha : b + s + cm - d ≤ b + sm + cm - d := by linarith
            by_cases h3 : b + sm - d ≤ 0
            · rw [max_eq_left h3, sub_zero, sub_zero]
              exact le_trans ha (le_max_right 0 _)
            · rw [max_eq_right (by linarith : 0 ≤ b + sm - d)]
              have := le_max_right (0 : ℚ) (b + sm + cm - d)
              linarith
        · rw [max_eq_right (by linarith : 0 ≤ b + s - d),
              max_eq_right (by linarith : 0 ≤ b + s + cm - d),
              max_eq_right (by linarith : 0 ≤ b + sm - d),
              max_eq_right (by linarith : 0 ≤ b + sm + cm - d)]
          linarith
      have hassoc : b + (s + cm) - d = b + s + cm - d := by ring
      rw [hassoc]
      linarith

/-- Expectation form of `weighted_max_sub_indicator_sum` over any finite weighted space `(Ω, μ)`. -/
theorem weighted_max_sub_expectation_bound {Ω : Type*} [Fintype Ω] {m : ℕ}
    (μ : Ω → ℚ) (hμ : ∀ x, 0 ≤ μ x)
    (b d : ℚ)
    (c : Fin m → ℚ) (hc : ∀ k, 0 ≤ c k)
    (E : Fin m → Ω → Bool)
    (p : Fin m → ℚ) (hp : ∀ k, (∑ x : Ω, if E k x = true then μ x else 0) ≤ p k) :
    let pref : ℕ → ℚ := fun j => b + ∑ k : Fin m, if k.val < j then c k else 0
    ∑ x : Ω, μ x * max (0 : ℚ) (b + (∑ k : Fin m, if E k x = true then c k else 0) - d) ≤
      (∑ x : Ω, μ x) * max 0 (b - d) +
      ∑ k : Fin m, p k * (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d)) := by
  intro pref
  have h1 : ∑ x : Ω, μ x *
      (max (0 : ℚ) (b + (∑ k : Fin m, if E k x = true then c k else 0) - d) - max 0 (b - d)) ≤
      ∑ x : Ω, μ x * ∑ k : Fin m, if E k x = true then
        (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d))
      else 0 :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (weighted_max_sub_indicator_sum b d c hc (fun k => E k x)) (hμ x)
  have h2 : ∑ x : Ω, μ x *
      (max (0 : ℚ) (b + (∑ k : Fin m, if E k x = true then c k else 0) - d) - max 0 (b - d)) =
      (∑ x : Ω, μ x * max (0 : ℚ) (b + (∑ k : Fin m, if E k x = true then c k else 0) - d)) -
      (∑ x : Ω, μ x) * max 0 (b - d) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h3 : (∑ x : Ω, μ x * ∑ k : Fin m, if E k x = true then
        (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d)) else 0) =
      ∑ k : Fin m, (∑ x : Ω, if E k x = true then μ x else 0) *
        (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hk : E k x = true <;> simp [hk]
  have h4 : ∑ k : Fin m, (∑ x : Ω, if E k x = true then μ x else 0) *
        (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d)) ≤
      ∑ k : Fin m, p k * (max 0 (pref (k.val + 1) - d) - max 0 (pref k.val - d)) := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hp k) ?_
    have hle : pref k.val ≤ pref (k.val + 1) := by
      dsimp only [pref]
      have : ∑ i : Fin m, (if i.val < k.val then c i else 0) ≤
          ∑ i : Fin m, (if i.val < k.val + 1 then c i else 0) :=
        Finset.sum_le_sum fun i _ => by
          by_cases hlt : i.val < k.val
          · have hlt' : i.val < k.val + 1 := by omega
            simp [hlt, hlt']
          · by_cases hlt' : i.val < k.val + 1
            · simp [hlt, hlt', hc i]
            · simp [hlt, hlt']
      linarith
    have : max (0 : ℚ) (pref k.val - d) ≤ max 0 (pref (k.val + 1) - d) :=
      max_le_max_left 0 (by linarith)
    linarith
  linarith

/-- Finite Abel summation identity rewriting an increment sum into a convex combination
of prefix values whenever `p 0 = 1` and `p (m + 1) = 0`.
Used with `weighted_max_sub_expectation_bound` for the 2D product-measure (`S_3 × S_5`)
zero-nesting `ConvexOrder L_7` bound over denominator `294`. -/
lemma abel_sum_increments (f p : ℕ → ℚ) :
    ∀ m : ℕ, p 0 = 1 → p (m + 1) = 0 →
      f 0 + ∑ k : Fin m, p (k.val + 1) * (f (k.val + 1) - f k.val) =
        ∑ k : Fin (m + 1), (p k.val - p (k.val + 1)) * f k.val := by
  have hgen : ∀ n : ℕ,
      p 0 * f 0 + ∑ k : Fin n, p (k.val + 1) * (f (k.val + 1) - f k.val) =
        p n * f n + ∑ k : Fin n, (p k.val - p (k.val + 1)) * f k.val := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
  intro m hp0 hpm
  have h := hgen m
  rw [hp0, one_mul] at h
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, hpm, sub_zero]
  linarith

/-- First stage of the 2D product-measure convex-order theorem on `Ω₁ × Ω₂`:
integrating out `Ω₁` via `weighted_max_sub_expectation_bound` and `abel_sum_increments`
replaces the random `Ω₁`-indicators with a convex combination of deterministic prefix sums. -/
theorem weighted_max_sub_product_stage1 {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {m₁ : ℕ}
    (μ₁ : Ω₁ → ℚ) (hμ₁ : ∀ x, 0 ≤ μ₁ x) (hμ₁_sum : ∑ x : Ω₁, μ₁ x = 1)
    (μ₂ : Ω₂ → ℚ) (hμ₂ : ∀ y, 0 ≤ μ₂ y)
    (d : ℚ) (w₀ : Ω₂ → ℚ) (w : Fin m₁ → Ω₂ → ℚ) (hw : ∀ k y, 0 ≤ w k y)
    (E₁ : Fin m₁ → Ω₁ → Bool) (p₁ : ℕ → ℚ)
    (hp₁_0 : p₁ 0 = 1) (hp₁_end : p₁ (m₁ + 1) = 0)
    (hp₁ : ∀ k : Fin m₁, (∑ x : Ω₁, if E₁ k x = true then μ₁ x else 0) ≤ p₁ (k.val + 1)) :
    ∑ y : Ω₂, μ₂ y * ∑ x : Ω₁, μ₁ x *
        max (0 : ℚ) (w₀ y + (∑ k : Fin m₁, if E₁ k x = true then w k y else 0) - d) ≤
      ∑ j : Fin (m₁ + 1), (p₁ j.val - p₁ (j.val + 1)) *
        ∑ y : Ω₂, μ₂ y * max (0 : ℚ) ((w₀ y + ∑ k : Fin m₁, if k.val < j.val then w k y else 0) - d) := by
  have hinner : ∀ y : Ω₂,
      ∑ x : Ω₁, μ₁ x * max (0 : ℚ) (w₀ y + (∑ k : Fin m₁, if E₁ k x = true then w k y else 0) - d) ≤
      ∑ j : Fin (m₁ + 1), (p₁ j.val - p₁ (j.val + 1)) *
        max (0 : ℚ) ((w₀ y + ∑ k : Fin m₁, if k.val < j.val then w k y else 0) - d) := by
    intro y
    have hb := weighted_max_sub_expectation_bound μ₁ hμ₁ (w₀ y) d (fun k => w k y) (fun k => hw k y)
      E₁ (fun k => p₁ (k.val + 1)) hp₁
    rw [hμ₁_sum, one_mul] at hb
    let f : ℕ → ℚ := fun j =>
      max (0 : ℚ) ((w₀ y + ∑ k : Fin m₁, if k.val < j then w k y else 0) - d)
    have hf0 : f 0 = max (0 : ℚ) (w₀ y - d) := by simp [f]
    have habel := abel_sum_increments f p₁ m₁ hp₁_0 hp₁_end
    rw [hf0] at habel
    exact le_trans hb (le_of_eq habel)
  calc ∑ y : Ω₂, μ₂ y * ∑ x : Ω₁, μ₁ x *
          max (0 : ℚ) (w₀ y + (∑ k : Fin m₁, if E₁ k x = true then w k y else 0) - d)
      ≤ ∑ y : Ω₂, μ₂ y * ∑ j : Fin (m₁ + 1), (p₁ j.val - p₁ (j.val + 1)) *
          max (0 : ℚ) ((w₀ y + ∑ k : Fin m₁, if k.val < j.val then w k y else 0) - d) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hinner y) (hμ₂ y)
    _ = ∑ j : Fin (m₁ + 1), (p₁ j.val - p₁ (j.val + 1)) *
          ∑ y : Ω₂, μ₂ y * max (0 : ℚ) ((w₀ y + ∑ k : Fin m₁, if k.val < j.val then w k y else 0) - d) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun y _ => by ring

/-- Complete 2D product-measure non-nested convex-order theorem on `Ω₁ × Ω₂`:
seals the zero-nesting `S_3 × S_5` Stage-7 bound over denominator `294` (`kind = 3`). -/
theorem weighted_max_sub_product_2d {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {m₁ m₂ : ℕ}
    (μ₁ : Ω₁ → ℚ) (hμ₁ : ∀ x, 0 ≤ μ₁ x) (hμ₁_sum : ∑ x : Ω₁, μ₁ x = 1)
    (μ₂ : Ω₂ → ℚ) (hμ₂ : ∀ y, 0 ≤ μ₂ y) (hμ₂_sum : ∑ y : Ω₂, μ₂ y = 1)
    (d base₀ : ℚ) (c₀ : Fin m₂ → ℚ) (hc₀ : ∀ k, 0 ≤ c₀ k)
    (base₁ : Fin m₁ → ℚ) (hb₁ : ∀ k, 0 ≤ base₁ k)
    (c₁ : Fin m₁ → Fin m₂ → ℚ) (hc₁ : ∀ k₁ k₂, 0 ≤ c₁ k₁ k₂)
    (E₁ : Fin m₁ → Ω₁ → Bool) (p₁ : ℕ → ℚ)
    (hp₁_0 : p₁ 0 = 1) (hp₁_end : p₁ (m₁ + 1) = 0)
    (hp₁_mono : ∀ j : Fin (m₁ + 1), p₁ (j.val + 1) ≤ p₁ j.val)
    (hp₁ : ∀ k : Fin m₁, (∑ x : Ω₁, if E₁ k x = true then μ₁ x else 0) ≤ p₁ (k.val + 1))
    (E₂ : Fin m₂ → Ω₂ → Bool) (p₂ : ℕ → ℚ)
    (hp₂_0 : p₂ 0 = 1) (hp₂_end : p₂ (m₂ + 1) = 0)
    (hp₂ : ∀ k : Fin m₂, (∑ y : Ω₂, if E₂ k y = true then μ₂ y else 0) ≤ p₂ (k.val + 1)) :
    let w₀ : Ω₂ → ℚ := fun y => base₀ + ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₀ k₂ else 0
    let w : Fin m₁ → Ω₂ → ℚ := fun k₁ y => base₁ k₁ + ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₁ k₁ k₂ else 0
    ∑ y : Ω₂, μ₂ y * ∑ x : Ω₁, μ₁ x *
        max (0 : ℚ) (w₀ y + (∑ k₁ : Fin m₁, if E₁ k₁ x = true then w k₁ y else 0) - d) ≤
      ∑ j₁ : Fin (m₁ + 1), (p₁ j₁.val - p₁ (j₁.val + 1)) *
        ∑ j₂ : Fin (m₂ + 1), (p₂ j₂.val - p₂ (j₂.val + 1)) *
          max (0 : ℚ) ((base₀ + ∑ k₁ : Fin m₁, if k₁.val < j₁.val then base₁ k₁ else 0) +
            (∑ k₂ : Fin m₂, if k₂.val < j₂.val then
              (c₀ k₂ + ∑ k₁ : Fin m₁, if k₁.val < j₁.val then c₁ k₁ k₂ else 0) else 0) - d) := by
  intro w₀ w
  have hw : ∀ k₁ y, 0 ≤ w k₁ y := fun k₁ y => by
    dsimp only [w]
    have hsum : 0 ≤ ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₁ k₁ k₂ else 0 :=
      Finset.sum_nonneg fun k₂ _ => by by_cases h : E₂ k₂ y = true <;> simp [h, hc₁ k₁ k₂]
    linarith [hb₁ k₁]
  have h1 := weighted_max_sub_product_stage1 μ₁ hμ₁ hμ₁_sum μ₂ hμ₂ d w₀ w hw E₁ p₁ hp₁_0 hp₁_end hp₁
  refine le_trans h1 (Finset.sum_le_sum fun j₁ _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hp₁_mono j₁)))
  let B₀ : ℚ := base₀ + ∑ k₁ : Fin m₁, if k₁.val < j₁.val then base₁ k₁ else 0
  let C : Fin m₂ → ℚ := fun k₂ => c₀ k₂ + ∑ k₁ : Fin m₁, if k₁.val < j₁.val then c₁ k₁ k₂ else 0
  have hC : ∀ k₂, 0 ≤ C k₂ := fun k₂ => add_nonneg (hc₀ k₂)
    (Finset.sum_nonneg fun k₁ _ => by by_cases h : k₁.val < j₁.val <;> simp [h, hc₁ k₁ k₂])
  have hrew : ∀ y : Ω₂,
      w₀ y + (∑ k₁ : Fin m₁, if k₁.val < j₁.val then w k₁ y else 0) =
      B₀ + ∑ k₂ : Fin m₂, if E₂ k₂ y = true then C k₂ else 0 := by
    intro y
    dsimp only [w₀, w, B₀, C]
    have hsplit : (∑ k₁ : Fin m₁, if k₁.val < j₁.val then
        (base₁ k₁ + ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₁ k₁ k₂ else 0) else 0) =
        (∑ k₁ : Fin m₁, if k₁.val < j₁.val then base₁ k₁ else 0) +
        (∑ k₁ : Fin m₁, if k₁.val < j₁.val then
          ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₁ k₁ k₂ else 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ => by by_cases h : k₁.val < j₁.val <;> simp [h]
    have hcomm : (∑ k₁ : Fin m₁, if k₁.val < j₁.val then
        ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₁ k₁ k₂ else 0 else 0) =
        ∑ k₂ : Fin m₂, if E₂ k₂ y = true then
          ∑ k₁ : Fin m₁, if k₁.val < j₁.val then c₁ k₁ k₂ else 0 else 0 := by
      calc (∑ k₁ : Fin m₁, if k₁.val < j₁.val then
              ∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₁ k₁ k₂ else 0 else 0)
          = ∑ k₁ : Fin m₁, ∑ k₂ : Fin m₂,
              if k₁.val < j₁.val then (if E₂ k₂ y = true then c₁ k₁ k₂ else 0) else 0 := by
            refine Finset.sum_congr rfl fun k₁ _ => by by_cases h : k₁.val < j₁.val <;> simp [h]
        _ = ∑ k₂ : Fin m₂, ∑ k₁ : Fin m₁,
              if k₁.val < j₁.val then (if E₂ k₂ y = true then c₁ k₁ k₂ else 0) else 0 := Finset.sum_comm
        _ = ∑ k₂ : Fin m₂, if E₂ k₂ y = true then
              ∑ k₁ : Fin m₁, if k₁.val < j₁.val then c₁ k₁ k₂ else 0 else 0 := by
            refine Finset.sum_congr rfl fun k₂ _ => by
              by_cases h : E₂ k₂ y = true <;> simp [h]
    have hcombine : (∑ k₂ : Fin m₂, if E₂ k₂ y = true then c₀ k₂ else 0) +
        (∑ k₂ : Fin m₂, if E₂ k₂ y = true then
          ∑ k₁ : Fin m₁, if k₁.val < j₁.val then c₁ k₁ k₂ else 0 else 0) =
        ∑ k₂ : Fin m₂, if E₂ k₂ y = true then
          (c₀ k₂ + ∑ k₁ : Fin m₁, if k₁.val < j₁.val then c₁ k₁ k₂ else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₂ _ => by by_cases h : E₂ k₂ y = true <;> simp [h]
    rw [hsplit, hcomm]
    linarith
  simp_rw [hrew]
  have hb₂ := weighted_max_sub_expectation_bound μ₂ hμ₂ B₀ d C hC E₂ (fun k₂ => p₂ (k₂.val + 1)) hp₂
  rw [hμ₂_sum, one_mul] at hb₂
  let f₂ : ℕ → ℚ := fun j₂ => max (0 : ℚ) (B₀ + (∑ k₂ : Fin m₂, if k₂.val < j₂ then C k₂ else 0) - d)
  have hf₂0 : f₂ 0 = max (0 : ℚ) (B₀ - d) := by simp [f₂]
  have habel₂ := abel_sum_increments f₂ p₂ m₂ hp₂_0 hp₂_end
  rw [hf₂0] at habel₂
  exact le_trans hb₂ (le_of_eq habel₂)

end MinMod9
