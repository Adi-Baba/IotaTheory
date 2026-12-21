import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite weighted Schur test for the real kernels of Paper 11 §7.4. -/

open Finset
namespace Chowla.Operator
variable {ι κ : Type}

theorem weighted_row (cols : Finset κ) (a x w : κ → ℝ) (hw : ∀ j, 0 < w j) :
    (∑ j ∈ cols, a j * x j) ^ 2 ≤
      (∑ j ∈ cols, |a j| * w j) * ∑ j ∈ cols, |a j| * x j ^ 2 / w j := by
  let f := fun j => |a j| * w j
  let g := fun j => |a j| * x j ^ 2 / w j
  have hf (j) : 0 ≤ f j := mul_nonneg (abs_nonneg _) (hw j).le
  have hg (j) : 0 ≤ g j := div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hw j).le
  have key (j) : |a j * x j| = √(f j) * √(g j) := by
    rw [← Real.sqrt_mul (hf j), ← Real.sqrt_sq_eq_abs (a j * x j)]
    congr 1
    dsimp [f, g]
    have hp := hw j
    field_simp
    rw [sq_abs, mul_comm]
  have he := abs_sum_le_sum_abs (fun j => a j * x j) cols
  simp_rw [key] at he
  have hs := he.trans (Real.sum_sqrt_mul_sqrt_le cols hf hg)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (sum_nonneg fun j _ => hf j),
    Real.sq_sqrt (sum_nonneg fun j _ => hg j)] at hsq
  exact hsq

/-- The two constants are the directional bounds. No matrix symmetry is required. -/
theorem weighted_schur (rows : Finset ι) (cols : Finset κ) (a : ι → κ → ℝ)
    (u : ι → ℝ) (w : κ → ℝ) (hu : ∀ i, 0 < u i) (hw : ∀ j, 0 < w j)
    (R C : ℝ) (hR : 0 ≤ R)
    (hr : ∀ i ∈ rows, (∑ j ∈ cols, |a i j| * w j) / u i ≤ R)
    (hc : ∀ j ∈ cols, ∑ i ∈ rows, |a i j| * u i ≤ C * w j) (x : κ → ℝ) :
    ∑ i ∈ rows, (∑ j ∈ cols, a i j * x j) ^ 2 ≤ R * C * ∑ j ∈ cols, x j ^ 2 := by
  calc
    _ ≤ ∑ i ∈ rows, R * u i * ∑ j ∈ cols, |a i j| * x j ^ 2 / w j := by
      apply sum_le_sum
      intro i hi
      apply (weighted_row cols (a i) x w hw).trans
      apply mul_le_mul_of_nonneg_right ((div_le_iff₀ (hu i)).mp (hr i hi))
      exact sum_nonneg fun j _ =>
        div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hw j).le
    _ = ∑ j ∈ cols, (∑ i ∈ rows, |a i j| * u i) * (R * x j ^ 2 / w j) := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hp := hw j
      apply (mul_le_mul_of_nonneg_right (hc j hj)
        (show 0 ≤ R * x j ^ 2 / w j by positivity)).trans
      exact le_of_eq (by field_simp)

end Chowla.Operator
