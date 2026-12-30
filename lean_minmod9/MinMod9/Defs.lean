import Mathlib

namespace MinMod9

/-- A finite covering system of `ℤ` whose moduli are distinct odd integers `> 1`. -/
structure OddCoveringSystem where
  moduli : Finset ℕ
  residue : ℕ → ℤ
  moduli_nonempty : moduli.Nonempty
  gt_one : ∀ m ∈ moduli, 1 < m
  odd_mod : ∀ m ∈ moduli, Odd m
  covers : ∀ x : ℤ, ∃ m ∈ moduli, x ≡ residue m [ZMOD m]

/-- Minimum modulus lower bound: every modulus in `C.moduli` is at least `m0`. -/
def minModGe (C : OddCoveringSystem) (m0 : ℕ) : Prop :=
  ∀ m ∈ C.moduli, m0 ≤ m

/-- Exact predicate for `min D = 9`. -/
def minModEq (C : OddCoveringSystem) (m0 : ℕ) : Prop :=
  m0 ∈ C.moduli ∧ minModGe C m0

/-- Finite product of residue rings `∏_{(p,e) ∈ L} Fin (p ^ e)`. -/
abbrev ProdFin : List (ℕ × ℕ) → Type
  | [] => PUnit
  | pe :: rest => Fin (pe.1 ^ pe.2) × ProdFin rest

instance instDecidableEqProdFin : (L : List (ℕ × ℕ)) → DecidableEq (ProdFin L)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | _ :: rest =>
    let _ := instDecidableEqProdFin rest
    inferInstanceAs (DecidableEq (_ × _))

instance instFintypeProdFin : (L : List (ℕ × ℕ)) → Fintype (ProdFin L)
  | [] => inferInstanceAs (Fintype PUnit)
  | _ :: rest =>
    let _ := instFintypeProdFin rest
    inferInstanceAs (Fintype (_ × _))

/-- Product of prime powers in `L`. -/
def listModProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun pe => pe.1 ^ pe.2).prod

/-- `X : ℕ` matches every component of `x : ProdFin L` modulo its prime power. -/
def Matches : (L : List (ℕ × ℕ)) → ℕ → ProdFin L → Prop
  | [], _, _ => True
  | pe :: rest, X, (a, y) => X ≡ a.val [MOD pe.1 ^ pe.2] ∧ Matches rest X y

lemma coprime_pow_listModProd {p e : ℕ} (hp : p.Prime) :
    ∀ {L : List (ℕ × ℕ)},
      (∀ q ∈ L, q.1.Prime ∧ q.1 ≠ p) →
      Nat.Coprime (p ^ e) (listModProd L)
  | [], _ => by simp [listModProd]
  | q :: rest, hL => by
    have hq := hL q (by simp)
    have hcop_pq : Nat.Coprime p q.1 := (hp.coprime_iff_not_dvd).2 fun hdvd =>
      hq.2 ((hq.1.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm
    have hcop_head : Nat.Coprime (p ^ e) (q.1 ^ q.2) := (hcop_pq.pow_left e).pow_right q.2
    have hcop_tail : Nat.Coprime (p ^ e) (listModProd rest) :=
      coprime_pow_listModProd hp (fun r hr => hL r (by simp [hr]))
    simpa [listModProd, List.map_cons, List.prod_cons] using hcop_head.mul_right hcop_tail

lemma matches_of_modEq_listModProd {X Y : ℕ} :
    ∀ {L : List (ℕ × ℕ)} {x : ProdFin L},
      X ≡ Y [MOD listModProd L] → Matches L Y x → Matches L X x
  | [], _, _, _ => trivial
  | pe :: rest, (_, y), hXY, ⟨h1, h2⟩ => by
    have hd1 : pe.1 ^ pe.2 ∣ listModProd (pe :: rest) := by simp [listModProd]
    have hd2 : listModProd rest ∣ listModProd (pe :: rest) := by simp [listModProd]
    exact ⟨(hXY.of_dvd hd1).trans h1, matches_of_modEq_listModProd (hXY.of_dvd hd2) h2⟩

/-- Chinese Remainder Theorem over a list of distinct prime powers. -/
theorem nat_crt_list :
    ∀ {L : List (ℕ × ℕ)},
      (L.map Prod.fst).Nodup →
      (∀ pe ∈ L, pe.1.Prime) →
      ∀ (x : ProdFin L), ∃ X : ℕ, Matches L X x
  | [], _, _, _ => ⟨0, trivial⟩
  | pe :: rest, hnodup, hprime, (a, y) => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hp : pe.1.Prime := hprime pe (by simp)
    have hprime_rest : ∀ q ∈ rest, q.1.Prime := fun q hq => hprime q (by simp [hq])
    obtain ⟨X2, hX2⟩ := nat_crt_list hnodup.2 hprime_rest y
    have hcop : Nat.Coprime (pe.1 ^ pe.2) (listModProd rest) :=
      coprime_pow_listModProd hp fun q hq =>
        ⟨hprime_rest q hq, fun heq => hnodup.1 (by simpa [heq] using List.mem_map_of_mem (f := Prod.fst) hq)⟩
    let k := Nat.chineseRemainder hcop a.val X2
    exact ⟨k.val, k.property.1, matches_of_modEq_listModProd k.property.2 hX2⟩

/-- `x : ProdFin L` lies in `r [ZMOD m]` on every prime factor of `m` appearing in `L`. -/
def HitByMod (m : ℕ) (r : ℤ) : (L : List (ℕ × ℕ)) → ProdFin L → Prop
  | [], _ => True
  | pe :: rest, (a, y) =>
      ((a.val : ℤ) ≡ r [ZMOD (pe.1 ^ m.factorization pe.1 : ℕ)]) ∧ HitByMod m r rest y

lemma modEq_implies_hitByMod {m X : ℕ} {r : ℤ} (hm : m ≠ 0) :
    ∀ {L : List (ℕ × ℕ)} {x : ProdFin L},
      (∀ pe ∈ L, m.factorization pe.1 ≤ pe.2) →
      Matches L X x →
      (X : ℤ) ≡ r [ZMOD m] →
      HitByMod m r L x
  | [], _, _, _, _ => trivial
  | pe :: rest, (a, y), hle, ⟨h1, h2⟩, hXr => by
    have hpow_le : pe.1 ^ m.factorization pe.1 ∣ pe.1 ^ pe.2 :=
      pow_dvd_pow pe.1 (hle pe (by simp))
    have hpow_m : pe.1 ^ m.factorization pe.1 ∣ m := Nat.ordProj_dvd m pe.1
    have hXa : (X : ℤ) ≡ (a.val : ℤ) [ZMOD (pe.1 ^ m.factorization pe.1 : ℕ)] := by
      exact_mod_cast (h1.of_dvd hpow_le)
    have hXr' : (X : ℤ) ≡ r [ZMOD (pe.1 ^ m.factorization pe.1 : ℕ)] :=
      hXr.of_dvd (Int.natCast_dvd_natCast.2 hpow_m)
    exact ⟨hXa.symm.trans hXr', modEq_implies_hitByMod hm (fun q hq => hle q (by simp [hq])) h2 hXr⟩

lemma lcm_ne_zero_of_covering (C : OddCoveringSystem) : C.moduli.lcm id ≠ 0 := by
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨m, hm, hmz⟩ := h
  have hgt := C.gt_one m hm
  simp at hmz
  omega

lemma lcm_odd_of_covering (C : OddCoveringSystem) : Odd (C.moduli.lcm id) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ C.moduli.lcm id := by omega
  have : ∃ m ∈ C.moduli, 2 ∣ m := by
    by_contra hnone
    push Not at hnone
    have hcop : Nat.Coprime 2 (C.moduli.lcm id) := by
      have hdvd : C.moduli.lcm id ∣ ∏ m ∈ C.moduli, m :=
        Finset.lcm_dvd fun m hm => Finset.dvd_prod_of_mem id hm
      exact (Nat.Coprime.prod_right fun m hm =>
        Nat.prime_two.coprime_iff_not_dvd.2 (hnone m hm)).coprime_dvd_right hdvd
    exact absurd h2 (Nat.prime_two.coprime_iff_not_dvd.1 hcop)
  obtain ⟨m, hm, hdm⟩ := this
  have hodd := C.odd_mod m hm
  rw [Nat.odd_iff] at hodd
  omega

lemma lcm_prime_ge_three (C : OddCoveringSystem) {p : ℕ}
    (hp : p ∈ (C.moduli.lcm id).primeFactors) : 3 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ C.moduli.lcm id := Nat.dvd_of_mem_primeFactors hp
  have hodd : Odd (C.moduli.lcm id) := lcm_odd_of_covering C
  have hne2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff] at hodd
    omega
  have := hpr.two_le
  omega

noncomputable def primePowerList (M : ℕ) : List (ℕ × ℕ) :=
  M.primeFactors.toList.map fun p => (p, M.factorization p)

lemma primePowerList_fst_nodup (M : ℕ) :
    ((primePowerList M).map Prod.fst).Nodup := by
  simp [primePowerList, Function.comp_def, Finset.nodup_toList]

lemma primePowerList_prime {M : ℕ} {pe : ℕ × ℕ}
    (hpe : pe ∈ primePowerList M) : pe.1.Prime := by
  simp only [primePowerList, List.mem_map, Finset.mem_toList] at hpe
  obtain ⟨p, hp, rfl⟩ := hpe
  exact Nat.prime_of_mem_primeFactors hp

theorem uncovered_tuple_contradicts_covering (C : OddCoveringSystem)
    (x : ProdFin (primePowerList (C.moduli.lcm id)))
    (huncov : ∀ m ∈ C.moduli, ¬ HitByMod m (C.residue m) (primePowerList (C.moduli.lcm id)) x) :
    False := by
  obtain ⟨X, hX⟩ := nat_crt_list (primePowerList_fst_nodup (C.moduli.lcm id))
    (fun _ h => primePowerList_prime h) x
  obtain ⟨m, hm, hcov⟩ := C.covers (X : ℤ)
  have hmdvd : m ∣ C.moduli.lcm id := Finset.dvd_lcm hm
  have hmne : m ≠ 0 := by have := C.gt_one m hm; omega
  have hMne : C.moduli.lcm id ≠ 0 := lcm_ne_zero_of_covering C
  have hle : ∀ pe ∈ primePowerList (C.moduli.lcm id), m.factorization pe.1 ≤ pe.2 := by
    intro pe hpe
    simp only [primePowerList, List.mem_map, Finset.mem_toList] at hpe
    obtain ⟨p, _, rfl⟩ := hpe
    exact (Nat.factorization_le_iff_dvd hmne hMne).2 hmdvd p
  exact huncov m hm (modEq_implies_hitByMod hmne hle hX hcov)

/-- Finite residue class `{x ∈ Fin (p^e) | x ≡ r [ZMOD p^f]}`. -/
def resClass (p e f : ℕ) (r : ℤ) : Finset (Fin (p ^ e)) :=
  Finset.univ.filter fun x => (x.val : ℤ) ≡ r [ZMOD (p ^ f : ℕ)]

lemma card_resClass_le (p e f : ℕ) (hp : 0 < p) (hf : f ≤ e) (r : ℤ) :
    (resClass p e f r).card ≤ p ^ (e - f) := by
  set m := p ^ f
  have hm_pos : 0 < m := pow_pos hp f
  set r0 : ℕ := (r % (m : ℤ)).toNat
  have hr0_lt : r0 < m := by
    have h1 : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r (by exact_mod_cast hm_pos.ne')
    have h2 : r % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast hm_pos)
    omega
  have hr0_mod : (r0 : ℤ) = r % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r (by exact_mod_cast hm_pos.ne'))
  let fMap : Fin (p ^ (e - f)) → Fin (p ^ e) := fun q =>
    ⟨q.val * m + r0, by
      have hpow : p ^ (e - f) * m = p ^ e := by rw [← pow_add, Nat.sub_add_cancel hf]
      have hq := q.isLt
      nlinarith⟩
  have hsub : resClass p e f r ⊆ Finset.univ.image fMap := by
    intro x hx
    rw [resClass, Finset.mem_filter] at hx
    have hmod : x.val % m = r0 := by
      have h1 : (x.val : ℤ) % (m : ℤ) = r % (m : ℤ) := hx.2
      rw [← hr0_mod] at h1
      exact_mod_cast h1
    have hdiv_lt : x.val / m < p ^ (e - f) := by
      have hpow : p ^ (e - f) * m = p ^ e := by rw [← pow_add, Nat.sub_add_cancel hf]
      have hxlt := x.isLt
      have hdm : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
      nlinarith
    refine Finset.mem_image.2 ⟨⟨x.val / m, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
    ext
    simp only [fMap]
    have hdm : m * (x.val / m) + x.val % m = x.val := Nat.div_add_mod x.val m
    linarith
  calc (resClass p e f r).card
      ≤ (Finset.univ.image fMap).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (p ^ (e - f)))).card := Finset.card_image_le
    _ = p ^ (e - f) := by simp

end MinMod9
