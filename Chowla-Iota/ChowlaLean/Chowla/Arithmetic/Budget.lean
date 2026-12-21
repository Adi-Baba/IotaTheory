import Chowla.Arithmetic.BandOverlap

/-! Quantitative ingredients for convergence of the variance bound. -/

open Finset
namespace Chowla.Paper11
noncomputable section

/-- Every bounded product contributes at least its reciprocal to the total mass. -/
theorem card_le_mass_mul (A : DivisorFamily) (Y : ℝ)
    (bounded : ∀ z ∈ A.tags, (z.2 : ℝ) ≤ Y) :
    (A.tags.card : ℝ) ≤ A.mass * Y := by
  rw [DivisorFamily.mass, sum_mul]
  calc
    _ = ∑ _z ∈ A.tags, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      have hpos : (0 : ℝ) < z.2 := by exact_mod_cast DivisorFamily.pos hz
      rw [inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
      exact bounded z hz

theorem product_cutoff {N K : ℕ} (hN : 1 ≤ Real.log N)
    (z : DivisorFamily.Tag) (hz : z ∈ (family K N).tags) :
    (z.2 : ℝ) ≤ Real.exp ((K : ℝ) * (Real.log N) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨T, d⟩ := z
  obtain ⟨ht, hd⟩ := mem_sigma.mp hz
  obtain ⟨hs, hsize⟩ := mem_powersetCard.mp ht
  change d ∈ products N T at hd
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hd
  dsimp only
  rw [Nat.cast_prod, Real.exp_nat_mul, ← hsize, ← card_attach (s := T), ← prod_const]
  apply prod_le_prod (fun i _ => by positivity)
  intro i _
  exact (mem_band.mp (mem_pi.mp hf i.val i.property)).1.2.trans
    (Real.exp_le_exp.mpr ((mem_eligible hN).mp (hs i.property)))

theorem card_at_quarter {N K : ℕ} (hN : 1 ≤ Real.log N)
    (hk : 4 * (K : ℝ) ≤ (Real.log N) ^ ((3 : ℝ) / 4)) :
    ((family K N).tags.card : ℝ) ≤ (family K N).mass * Real.exp (Real.log N / 4) := by
  apply card_le_mass_mul
  intro z hz
  apply (product_cutoff hN z hz).trans
  apply Real.exp_le_exp.mpr
  have hp : 0 < Real.log N := by linarith
  have h := mul_le_mul_of_nonneg_right hk
    (Real.rpow_pos_of_pos hp ((1 : ℝ) / 4)).le
  rw [← Real.rpow_add hp, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at h
  linarith

private theorem scaled_overlap {B F V C S c : ℝ} (hB : 0 < B) (hV : 0 < V)
    (hc : 0 < c) (hC : 0 ≤ C) (hl : c * F ≤ V) (h : B * S ≤ C * F * V) :
    S / V ^ 2 ≤ (C / c) / B := by
  rw [div_le_div_iff₀ (by positivity) hB, div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ = B * S * c := by ring
    _ ≤ C * F * V * c := mul_le_mul_of_nonneg_right h hc.le
    _ = C * V * (c * F) := by ring
    _ ≤ C * V * V := mul_le_mul_of_nonneg_left hl (mul_nonneg hC hV.le)
    _ = _ := by ring

private theorem rounding_bound {N D V : ℝ} (hn : 0 < N) (hl : 1 ≤ Real.log N)
    (hd : 0 ≤ D) (hv : 0 < V) (h : D ≤ V * Real.exp (Real.log N / 4)) :
    (D + V) ^ 2 / (N * V ^ 2) ≤ 4 / Real.exp (Real.log N / 2) := by
  have hq : 1 ≤ Real.exp (Real.log N / 4) := Real.one_le_exp (by linarith)
  have h1 : D + V ≤ 2 * V * Real.exp (Real.log N / 4) := by
    linarith [mul_le_mul_of_nonneg_left hq hv.le]
  have he : Real.exp (Real.log N / 4) ^ 2 * Real.exp (Real.log N / 2) = N := by
    rw [sq, ← Real.exp_add, ← Real.exp_add,
      show Real.log N / 4 + Real.log N / 4 + Real.log N / 2 = Real.log N by ring,
      Real.exp_log hn]
  rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
  calc
    _ ≤ (2 * V * Real.exp (Real.log N / 4)) ^ 2 * Real.exp (Real.log N / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (Real.exp_pos _).le
    _ = 4 * V ^ 2 * (Real.exp (Real.log N / 4) ^ 2 * Real.exp (Real.log N / 2)) := by ring
    _ = _ := by rw [he]; ring

theorem budget_bound {N K : ℕ} (hk : 0 < K) (hn : 0 < N)
    (hN : 1 ≤ Real.log N) (hB : 0 < (eligible N).card)
    (hcut : 4 * (K : ℝ) ≤ (Real.log N) ^ ((3 : ℝ) / 4))
    (upper : ∀ i, bandMass N i ≤ 16) {c : ℝ} (hc : 0 < c)
    (hv : 0 < (family K N).mass)
    (lower : c * ((family K N).choices.card : ℝ) ≤ (family K N).mass) :
    (family K N).varianceBudget N ≤
      (((K : ℝ)^2 * 17^K) / c) / (eligible N).card + 4 / Real.exp (Real.log N / 2) := by
  have hn' : (0 : ℝ) < N := by positivity
  unfold DivisorFamily.varianceBudget
  rw [add_div, mul_div_mul_left _ _ hn'.ne']
  apply add_le_add
  · apply scaled_overlap (by positivity) hv hc (by positivity) lower
    exact (family_overlap hk hN upper).trans_eq (by ring)
  · exact rounding_bound hn' hN (by positivity) hv (card_at_quarter hN hcut)

end
end Chowla.Paper11
