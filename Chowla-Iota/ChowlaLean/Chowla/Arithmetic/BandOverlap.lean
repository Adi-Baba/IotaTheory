import Chowla.Arithmetic.BandMass
import Chowla.Arithmetic.Overlap
import Mathlib.Algebra.GCDMonoid.Nat

/-! An upper bound for the aggregate pair overlap via a fixed first product.
A band contributes at most one prime dividing the fixed product. -/

open Finset
namespace Chowla.Paper11
noncomputable section

private theorem factor_of_product {N i p : ℕ} {T : Choice} (hN : 1 ≤ Real.log N)
    {f : (j : ℕ) → j ∈ T → ℕ} (hf : f ∈ T.pi (band N)) (hp : p ∈ band N i)
    (hd : p ∣ ∏ j ∈ T.attach, f j.val j.property) : ∃ hi : i ∈ T, p = f i hi := by
  have hprime := (mem_band.mp hp).2
  obtain ⟨j, _, hj⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  have hm := mem_pi.mp hf j.val j.property
  have he := (Nat.prime_dvd_prime_iff_eq hprime (mem_band.mp hm).2).mp hj
  have hij := same_band hN hp (he.symm ▸ hm)
  subst i
  exact ⟨j.property, he⟩

theorem coprime_products {N d e : ℕ} {T U : Choice} (hN : 1 ≤ Real.log N)
    (hd : d ∈ products N T) (he : e ∈ products N U) (disj : Disjoint T U) :
    d.Coprime e := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hd
  obtain ⟨g, hg, rfl⟩ := mem_image.mp he
  apply Nat.Coprime.prod_right
  intro i _
  have hp := mem_pi.mp hg i.val i.property
  apply Nat.Coprime.symm
  apply (mem_band.mp hp).2.coprime_iff_not_dvd.mpr
  intro hdiv
  obtain ⟨hi, _⟩ := factor_of_product hN hf hp hdiv
  exact disjoint_left.mp disj hi i.property

theorem band_gcd_sum {N d : ℕ} {T : Choice} (hN : 1 ≤ Real.log N)
    (hd : d ∈ products N T) (i : ℕ) :
    (∑ p ∈ band N i, (d.gcd p : ℝ) / p) ≤ bandMass N i + 1 := by
  let S := (band N i).filter (· ∣ d)
  have hcard : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hd
    obtain ⟨_, ep⟩ := factor_of_product hN hf (mem_filter.mp hp).1 (mem_filter.mp hp).2
    obtain ⟨_, eq⟩ := factor_of_product hN hf (mem_filter.mp hq).1 (mem_filter.mp hq).2
    exact ep.trans eq.symm
  calc
    _ ≤ ∑ p ∈ band N i, ((p : ℝ)⁻¹ + if p ∣ d then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      have hpr := (mem_band.mp hp).2
      by_cases h : p ∣ d
      · rw [if_pos h, Nat.gcd_eq_right h, div_self (by exact_mod_cast hpr.ne_zero)]
        exact le_add_of_nonneg_left (by positivity)
      · rw [if_neg h, ((hpr.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one)]
        simp
    _ ≤ _ := by
      rw [sum_add_distrib, sum_boole]
      exact add_le_add_right (show (S.card : ℝ) ≤ 1 by exact_mod_cast hcard) _

private theorem gcd_prod_le {α : Type} (s : Finset α) (f : α → ℕ) {d : ℕ} (hd : 0 < d) :
    d.gcd (∏ i ∈ s, f i) ≤ ∏ i ∈ s, d.gcd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_pos_of_pos_left _ hd))
    exact gcd_mul_dvd_mul_gcd d _ _

theorem lcm_reciprocal {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ((d.lcm e : ℕ) : ℝ)⁻¹ = (d : ℝ)⁻¹ * ((d.gcd e : ℝ) / e) := by
  have h0 : (0 : ℝ) < d.lcm e := by exact_mod_cast Nat.lcm_pos hd he
  have hg : (d.gcd e : ℝ) * (d.lcm e : ℝ) = d * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  field_simp
  nlinarith only [hg]

theorem lcm_sum_le {N d : ℕ} {T : Choice} (hN : 1 ≤ Real.log N)
    (hd : d ∈ products N T) (U : Choice) (upper : ∀ i, bandMass N i ≤ 16) :
    (∑ e ∈ products N U, ((d.lcm e : ℕ) : ℝ)⁻¹) ≤ (d : ℝ)⁻¹ * 17 ^ U.card := by
  have hd' := products_pos hd
  calc
    _ = (d : ℝ)⁻¹ * ∑ e ∈ products N U, (d.gcd e : ℝ) / e := by
      rw [mul_sum]
      exact sum_congr rfl fun _ he => lcm_reciprocal hd' (products_pos he)
    _ ≤ (d : ℝ)⁻¹ * ∏ i ∈ U, ∑ p ∈ band N i, (d.gcd p : ℝ) / p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold products
      rw [sum_image (product_injective hN U), prod_sum]
      apply sum_le_sum
      intro f _
      rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast gcd_prod_le U.attach (fun i => f i.val i.property) hd'
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← prod_const]
      apply prod_le_prod (fun i _ => sum_nonneg fun _ _ => by positivity)
      intro i _
      linarith [band_gcd_sum hN hd i, upper i]

theorem intersect_count {I T : Choice} {K : ℕ} (hk : 0 < K) (ht : T ∈ I.powersetCard K) :
    I.card * ((I.powersetCard K).filter (fun U => ¬ Disjoint T U)).card ≤
      K ^ 2 * (I.powersetCard K).card := by
  obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp ht
  have hi : 0 < I.card := by have := card_le_card hsub; omega
  let S := fun i => (I.powersetCard K).filter (fun U => ({i} : Choice) ⊆ U)
  have hinc : ((I.powersetCard K).filter (fun U => ¬ Disjoint T U)) ⊆ T.biUnion S := by
    intro U hu
    obtain ⟨hu, h⟩ := mem_filter.mp hu
    obtain ⟨i, hit, hiu⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨i, hit, mem_filter.mpr ⟨hu, singleton_subset_iff.mpr hiu⟩⟩
  have hcard : ∑ i ∈ T, (S i).card = K * (I.card - 1).choose (K - 1) := by
    have hc (i) (h : i ∈ T) : (S i).card = (I.card - 1).choose (K - 1) := by
      unfold S
      rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr (hsub h))
        (by rw [card_singleton]; exact hk), card_singleton]
    rw [sum_congr rfl hc, sum_const, hsize, smul_eq_mul]
  have bound := (card_le_card hinc).trans card_biUnion_le
  rw [hcard] at bound
  have heq := Nat.add_one_mul_choose_eq (I.card - 1) (K - 1)
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hk] at heq
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [card_powersetCard, ← mul_assoc, mul_comm I.card K, mul_assoc, heq]
  exact le_of_eq (by ring)

private theorem fixed_overlap {N d K : ℕ} {T : Choice} (hk : 0 < K)
    (hN : 1 ≤ Real.log N) (hd : d ∈ products N T)
    (ht : T ∈ (family K N).choices) (upper : ∀ i, bandMass N i ≤ 16) :
    ((eligible N).card : ℝ) *
      (∑ z ∈ (family K N).tags, (((d.lcm z.2 : ℕ) : ℝ)⁻¹ - (d : ℝ)⁻¹ * (z.2 : ℝ)⁻¹)) ≤
      ((K : ℝ) ^ 2 * ((family K N).choices.card : ℝ)) * ((d : ℝ)⁻¹ * 17 ^ K) := by
  let F := (eligible N).powersetCard K
  let s := F.filter (fun U => ¬ Disjoint T U)
  let cost := (d : ℝ)⁻¹ * 17 ^ K
  have hs : ((eligible N).card : ℝ) * (s.card : ℝ) ≤ (K : ℝ)^2 * (F.card : ℝ) := by
    exact_mod_cast (intersect_count (I := eligible N) (T := T) hk ht)
  rw [DivisorFamily.tags, sum_sigma]
  calc
    _ ≤ ((eligible N).card : ℝ) * ∑ U ∈ F, if ¬ Disjoint T U then cost else 0 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro U hu
      change (∑ e ∈ products N U, (((d.lcm e : ℕ) : ℝ)⁻¹ - (d : ℝ)⁻¹ * (e : ℝ)⁻¹)) ≤ _
      split
      · have hcard : U.card = K := (mem_powersetCard.mp hu).2
        have h := lcm_sum_le hN hd U upper
        rw [hcard] at h
        exact (sum_le_sum fun e _ => sub_le_self _ (by positivity)).trans h
      · next h =>
        apply le_of_eq
        exact sum_eq_zero fun e he =>
          DivisorFamily.coprime_contribution (coprime_products hN hd he (not_not.mp h))
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (show 0 ≤ cost by unfold cost; positivity)

/-- Sum over all ordered pairs, retaining a single mass factor. -/
theorem family_overlap {N K : ℕ} (hk : 0 < K)
    (hN : 1 ≤ Real.log N) (upper : ∀ i, bandMass N i ≤ 16) :
    ((eligible N).card : ℝ) * (family K N).overlap ≤
      (K : ℝ)^2 * ((family K N).choices.card : ℝ) * (family K N).mass * 17 ^ K := by
  rw [DivisorFamily.overlap_eq, DivisorFamily.mass, mul_sum, mul_sum, sum_mul]
  apply sum_le_sum
  intro z hz
  obtain ⟨ht, hd⟩ := mem_sigma.mp hz
  rw [mul_assoc _ ((z.2 : ℝ)⁻¹) _]
  exact fixed_overlap (T := z.1) hk hN hd ht upper

end
end Chowla.Paper11
