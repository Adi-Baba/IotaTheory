import Chowla.Operators.SchurBounds
import Mathlib.Tactic.Linarith

/-! Paper 11 §8. Real analogue of the rational inequality in Paper11Trace.lean.
The endpoint set need not contain all the intermediate coordinates. -/

open Finset
namespace Chowla.Operator
variable {ι κ : Type}

noncomputable def gram (coords : Finset κ) (u : ι → κ → ℝ) (i j : ι) : ℝ :=
  ∑ k ∈ coords, u i k * u j k

theorem gram_pair (coords : Finset κ) (u : ι → κ → ℝ) (i j : ι) :
    2 * gram coords u i j ≤ gram coords u i i + gram coords u j j := by
  unfold gram
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  nlinarith [sq_nonneg (u i k - u j k)]

theorem restricted_trace (ends : Finset ι) (coords : Finset κ) (u : ι → κ → ℝ)
    (edge : ι → ι → Prop) [DecidableRel edge] (D : ℕ)
    (symm : ∀ i j, edge i j ↔ edge j i)
    (cover : ∀ i ∈ ends, ∀ j ∈ ends, ¬edge i j → gram coords u i j = 0)
    (degree : ∀ i ∈ ends, (ends.filter (edge i)).card ≤ D) :
    ∑ i ∈ ends, ∑ j ∈ ends, gram coords u i j ≤
      (D : ℝ) * ∑ i ∈ ends, gram coords u i i := by
  let B := gram coords u
  let W := fun i j => if edge i j then B i i else 0
  have pair (i) (hi : i ∈ ends) (j) (hj : j ∈ ends) :
      2 * B i j ≤ W i j + W j i := by
    by_cases h : edge i j
    · simp only [W, if_pos h, if_pos ((symm i j).mp h)]
      exact gram_pair coords u i j
    · have h' := mt (symm j i).mp h
      simp [W, B, h, h', cover i hi j hj h]
  have single : (∑ i ∈ ends, ∑ j ∈ ends, W i j) ≤ D * ∑ i ∈ ends, B i i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    unfold W
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hpos : 0 ≤ B i i := sum_nonneg fun k _ => mul_self_nonneg _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree i hi)) hpos
  have double := sum_le_sum (s := ends) fun i hi =>
    sum_le_sum (s := ends) fun j hj => pair i hi j hj
  simp only [← mul_sum, sum_add_distrib] at double
  rw [sum_comm (f := fun i j => W j i)] at double
  change (∑ i ∈ ends, ∑ j ∈ ends, B i j) ≤ (D : ℝ) * ∑ i ∈ ends, B i i
  linarith only [double, single]

end Chowla.Operator
