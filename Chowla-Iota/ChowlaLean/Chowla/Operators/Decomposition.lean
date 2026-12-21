import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! One local coordinate of the orthogonal splitting in Paper 11 §7.1.
No uniformity is imposed on the atomic weights. -/

open Finset
namespace Chowla.Operator
variable {α : Type} [Fintype α]

noncomputable def average (π f : α → ℝ) : ℝ := ∑ x, π x * f x

theorem centered_mean (π f : α → ℝ) (hπ : ∑ x, π x = 1) :
    average π (fun x => f x - average π f) = 0 := by
  unfold average
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ, one_mul, sub_self]

theorem split_energy (π f : α → ℝ) (hπ : ∑ x, π x = 1) :
    average π (fun x => f x ^ 2) =
      (average π f) ^ 2 + average π (fun x => (f x - average π f) ^ 2) := by
  let m := average π f
  have identity (x : α) : π x * (f x - m) ^ 2 =
      π x * f x ^ 2 - π x * f x * (2 * m) + π x * m ^ 2 := by ring
  change ∑ x, π x * f x ^ 2 = m ^ 2 + ∑ x, π x * (f x - m) ^ 2
  simp only [identity, sum_add_distrib, sum_sub_distrib, ← sum_mul, hπ]
  change _ = m ^ 2 + ((_ - m * (2 * m)) + 1 * m ^ 2)
  ring

end Chowla.Operator
