import Chowla.Determinant.RootCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Finite path averaging for Paper 11 §6.3. A random coordinate is indexed
by a distinct prime. Repeated visits to that prime share their coordinate. -/

open Finset
namespace Chowla.Path
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → Type}
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- An assignment of one requested value per distinct coordinate has mass
    given by the product of the individual weights. -/
theorem prescribed_lines (π : ∀ i, L i → ℝ) (target : ∀ i, L i) :
    (∑ ω ∈ Fintype.piFinset (fun i => (univ : Finset (L i))),
      ∏ i, if ω i = target i then π i (ω i) else 0) =
      ∏ i, π i (target i) := by
  rw [← prod_univ_sum (fun i => (univ : Finset (L i)))
      (fun i x => if x = target i then π i x else 0)]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem incompatible {α β : Type} (pr : α → ι) (request : α → β)
    {a b : α} (same : pr a = pr b) (conflict : request a ≠ request b) :
    ¬ ∃ ω : ι → β, ∀ j, ω (pr j) = request j := by
  rintro ⟨ω, h⟩
  exact conflict ((h a).symm.trans ((congrArg ω same).trans (h b)))

/-- Summing a uniform counting error over paths costs the absolute weight
    sum. No independence among different paths is required. -/
theorem discrepancy {α : Type} (paths : Finset α) (w count model : α → ℝ)
    (ε : ℝ) (herr : ∀ i ∈ paths, |count i - model i| ≤ ε) :
    |(∑ i ∈ paths, w i * count i) - ∑ i ∈ paths, w i * model i| ≤
      (∑ i ∈ paths, |w i|) * ε := by
  rw [← sum_sub_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (herr i hi) (abs_nonneg _)

end Chowla.Path
