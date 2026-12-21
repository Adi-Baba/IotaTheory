import Chowla.Analysis.Boxes

/-! Explicit boundary loss for the logarithmic partition of (3). -/

open Finset Filter
namespace Chowla.Paper11
open Extraction
noncomputable section

theorem strip_count {s : Finset ℕ} {d : ℕ} {W : ℝ} (hd : 0 < d) (hw : 0 ≤ W)
    (hs : ∀ r ∈ s, ∀ t ∈ s, (d : ℝ) * r - d * t ≤ W) :
    (s.card : ℝ) ≤ W * (d : ℝ)⁻¹ + 1 := by
  rcases s.eq_empty_or_nonempty with he | he
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  let a := s.min' he
  let b := s.max' he
  have ha : a ∈ s := s.min'_mem he
  have hb : b ∈ s := s.max'_mem he
  have sub : s ⊆ Icc a b := fun r hr => mem_Icc.mpr ⟨s.min'_le r hr, s.le_max' r hr⟩
  have hle := card_le_card sub
  rw [Nat.card_Icc] at hle
  have hab : a ≤ b := s.min'_le b hb
  have hh : (s.card : ℝ) + a ≤ b + 1 := by exact_mod_cast (show s.card + a ≤ b+1 by omega)
  rw [← div_eq_mul_inv, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [hs b hb a ha, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem shifted_bounds {N d r h : ℕ} (hd : 0 < d) (hr : r ∈ quotientBlock N h d) :
    N < d*r-h ∧ d*r-h ≤ 2*N ∧ ((d*r-h : ℕ) : ℝ) = d*(r : ℝ)-h := by
  obtain ⟨a,b⟩ := (mem_quotientBlock hd).mp hr
  exact ⟨by omega, by omega, by rw [Nat.cast_sub (by omega), Nat.cast_mul]⟩

theorem strip_error {N d : ℕ} (h j : ℕ) {c : ℝ} (hc : 0 < c)
    (hn : 2 ≤ N) (hd : 0 < d) :
    (∑ r ∈ quotientBlock N h d, |extracted (primes N j) (d*r-h) -
      kept N c (primes N j) (d*r-h)|) ≤
      (3 * N * (Real.exp c - 1) * (d : ℝ)⁻¹ + 2) * factorBound j := by
  have hq := sub_nonneg.mpr (Real.one_le_exp hc.le)
  let R := quotientBlock N h d
  let A := R.filter (fun r => ((d*r-h : ℕ) : ℝ) ≤ N * Real.exp c)
  let B := R.filter (fun r => 2 * (N : ℝ) < ((d*r-h : ℕ) : ℝ) * Real.exp c)
  have hA : (A.card : ℝ) ≤ N * (Real.exp c - 1) * (d : ℝ)⁻¹ + 1 := by
    apply strip_count hd (by positivity)
    intro r hr t ht
    obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
    have a := shifted_bounds hd hr1
    have b := shifted_bounds hd (mem_filter.mp ht).1
    have hl : (N : ℝ) < ((d*t-h : ℕ) : ℝ) := by exact_mod_cast b.1
    linarith only [a.2.2, b.2.2, hl, hr2]
  have hB : (B.card : ℝ) ≤ 2 * N * (Real.exp c - 1) * (d : ℝ)⁻¹ + 1 := by
    apply strip_count hd (by positivity)
    intro r hr t ht
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    have a := shifted_bounds hd (mem_filter.mp hr).1
    have b := shifted_bounds hd ht1
    have hu : ((d*r-h : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast a.2.1
    have hu' : ((d*t-h : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast b.2.1
    linarith only [a.2.2, b.2.2, hu, ht2, mul_le_mul_of_nonneg_right hu' hq]
  apply (sum_le_sum (s := R) (fun r hr =>
    kept_diff_le j hc hn (shifted_bounds hd hr).1 (shifted_bounds hd hr).2.1)).trans
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (factorBound_pos _).le
  change (A.card : ℝ) + B.card ≤ _
  linarith only [hA,hB]

def keptTest (N h : ℕ) (c : ℝ) (D P : Finset ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ r ∈ quotientBlock N h d, γ r * kept N c P (d*r-h)

theorem boundary_error {N : ℕ} (h j : ℕ) {c : ℝ} (hc : 0 < c) (hn : 2 ≤ N)
    (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d) (γ : ℕ → ℝ) (hg : ∀ r, |γ r| ≤ 1) :
    |extractedTest N h D (primes N j) γ - keptTest N h c D (primes N j) γ| ≤
      (3 * N * (Real.exp c - 1) * mass D + 2 * D.card) * factorBound j := by
  unfold extractedTest keptTest
  simp only [← sum_sub_distrib, ← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ D, (3 * N * (Real.exp c - 1) * (d : ℝ)⁻¹ + 2) * factorBound j := by
      apply sum_le_sum
      intro d hm
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (strip_error h j hc hn (hd d hm))
      apply sum_le_sum
      intro r _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hg r)
    _ = _ := by rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      mul_comm _ (2 : ℝ)]; rfl

theorem eventual_card_small (K : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, ∀ T ∈ (family K N).choices, ((products N T).card : ℝ) ≤ u*N := by
  have hg := Real.tendsto_exp_atTop.comp
    (log_cutoff.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hg.eventually (eventually_ge_atTop u⁻¹),
    eventual_separation K 0, eventually_gt_atTop 0,
    log_cutoff.eventually (eventually_ge_atTop 0)] with N he hs hn hl
  intro T ht
  apply (small_card (Real.exp_pos _).le (fun d h => ⟨products_pos h, hs T ht d h⟩)).trans
  have h : 1 ≤ u * Real.exp (Real.log N / 4) := by
    have h' : u⁻¹ ≤ Real.exp (Real.log N / 4) := he
    simpa [hu.ne'] using mul_le_mul_of_nonneg_left h' hu.le
  calc
    _ ≤ u * Real.exp (Real.log N / 4) * Real.exp (level N 0) :=
      le_mul_of_one_le_left (Real.exp_pos _).le h
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hu.le
      rw [← Real.le_log_iff_exp_le (by positivity)]
      simp only [level, pow_zero, mul_one]
      linarith

theorem exists_mesh (K j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ Real.exp c < 2 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ T ∈ (family K N).choices, ∀ h : ℕ, ∀ γ : ℕ → ℝ, (∀ r, |γ r| ≤ 1) →
        |extractedTest N h (products N T) (primes N j) γ -
          keptTest N h c (products N T) (primes N j) γ| ≤ t * N := by
  let F := factorBound j
  let B : ℝ := 16^K
  let u := min (1/2 : ℝ) (t / ((3*B+2)*F))
  have hf : 0 < F := factorBound_pos _
  have hb : 0 < B := by unfold B; positivity
  have hu : 0 < u := by unfold u; positivity
  have hu' : u * ((3*B+2)*F) ≤ t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let c := Real.log (1+u)
  have hc : 0 < c := Real.log_pos (by linarith)
  have he : Real.exp c = 1+u := Real.exp_log (by positivity)
  refine ⟨c, hc, by linarith [show u ≤ 1/2 from min_le_left _ _], ?_⟩
  filter_upwards [eventual_card_small K hu, eventual_product_mass K,
    eventually_ge_atTop 2] with N hd hm hn
  intro T ht' h γ hg
  apply (boundary_error h j hc hn _ (fun _ hm' => products_pos hm') γ hg).trans
  rw [he, add_sub_cancel_left]
  calc
    _ ≤ (3 * N * u * B + 2 * (u * N)) * F := by
      apply mul_le_mul_of_nonneg_right _ hf.le
      exact add_le_add (mul_le_mul_of_nonneg_left (hm T ht') (by positivity))
        (mul_le_mul_of_nonneg_left (hd T ht') (by norm_num))
    _ = u * ((3*B+2)*F) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu' (by positivity)

end
end Chowla.Paper11
