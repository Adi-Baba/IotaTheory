import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite energy split behind Paper 11 (8). B, M, N stand for absolute
values of polynomials. This lemma makes no analytic estimates for them. -/

open Finset
namespace Chowla.Analysis

/-- Use the small factor B on the ordinary range and the bound on M
on the exceptional range. The weights can represent lengths of cells. -/
theorem major_energy_split {ι : Type} (s : Finset ι) (w B M N : ι → ℝ)
    (threshold bound saving : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hB : ∀ i ∈ s, |B i| ≤ bound) (hM : ∀ i ∈ s, |M i| ≤ saving) :
    (∑ i ∈ s, w i * (B i * M i * N i) ^ 2) ≤
      threshold ^ 2 * (∑ i ∈ s, w i * (M i * N i) ^ 2) +
      (bound * saving) ^ 2 * ∑ i ∈ s with threshold < |B i|, w i * N i ^ 2 := by
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hw' := hw i hi
  split
  · have hb : (B i * M i) ^ 2 ≤ (bound * saving) ^ 2 := by
      rw [← sq_abs, abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hB i hi) (hM i hi) (abs_nonneg _) ((abs_nonneg _).trans (hB i hi))) 2
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_pow (B i * M i)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) hw').trans_eq (by ring)
  · next h =>
    have hb := pow_le_pow_left₀ (abs_nonneg (B i)) (le_of_not_gt h) 2
    rw [sq_abs] at hb
    rw [mul_zero, add_zero, mul_assoc (B i), mul_pow (B i)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) hw').trans_eq (by ring)

end Chowla.Analysis
