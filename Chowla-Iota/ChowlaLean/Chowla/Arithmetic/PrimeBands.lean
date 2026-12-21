import Chowla.Foundations.DiscreteIota

/-! Finite input for the transfer. A choice T indexes the set of products A_T.
The tags retain multiplicities across choices. No distribution or size bound is built in. -/

open Finset
namespace Chowla
noncomputable section

abbrev Choice := Finset ℕ

structure DivisorFamily where
  choices : Finset Choice
  products : Choice → Finset ℕ
  positive : ∀ T ∈ choices, ∀ d ∈ products T, 0 < d

namespace DivisorFamily

abbrev Tag := Σ _ : Choice, ℕ

def tags (A : DivisorFamily) : Finset Tag := A.choices.sigma A.products

theorem pos {A : DivisorFamily} {z : Tag} (hz : z ∈ A.tags) : 0 < z.2 :=
  A.positive _ (mem_sigma.mp hz).1 _ (mem_sigma.mp hz).2

def weight (A : DivisorFamily) (n : ℕ) : ℝ :=
  ∑ z ∈ A.tags, if z.2 ∣ n then (1 : ℝ) else 0

def mass (A : DivisorFamily) : ℝ := ∑ z ∈ A.tags, (z.2 : ℝ)⁻¹

theorem mass_nonneg (A : DivisorFamily) : 0 ≤ A.mass := by
  unfold mass
  exact sum_nonneg fun _ _ => by positivity

theorem mass_pos {A : DivisorFamily} (hne : A.tags.Nonempty) : 0 < A.mass := by
  apply sum_pos _ hne
  intro z hz
  have := pos hz
  positivity

theorem weight_by_choice (A : DivisorFamily) (m : ℕ) :
    A.weight m = ∑ T ∈ A.choices, ∑ d ∈ A.products T, if d ∣ m then (1 : ℝ) else 0 := by
  unfold weight tags
  rw [sum_sigma]

theorem mass_by_choice (A : DivisorFamily) :
    A.mass = ∑ T ∈ A.choices, ∑ d ∈ A.products T, (d : ℝ)⁻¹ := by
  unfold mass tags
  rw [sum_sigma]

end DivisorFamily
end
end Chowla
