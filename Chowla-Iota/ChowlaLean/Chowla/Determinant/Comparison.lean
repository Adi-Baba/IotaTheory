import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coprimality in Paper 11 (7). Natural numbers avoid sign ambiguity for
    cofactors. We use ℤ for the signed determinant. -/

namespace Chowla.Determinant

theorem common_cofactor_iff {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (x y : ℕ) :
    (∃ r : ℕ, x = a * r ∧ y = b * r) ↔ b * x = a * y := by
  constructor
  · rintro ⟨r, rfl, rfl⟩
    ring
  · intro h
    have hax : a ∣ x := hab.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_right _ _)
    obtain ⟨r, rfl⟩ := hax
    refine ⟨r, rfl, Nat.mul_left_cancel ha ?_⟩
    rw [← h]
    ring

theorem determinant_iff {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (m n l s H : ℕ) :
    (∃ r : ℕ, m * n + H = a * r ∧ l * s + H = b * r) ↔
      (b : ℤ) * m * n - a * l * s = (H : ℤ) * (a - b : ℤ) := by
  rw [common_cofactor_iff ha hab]
  have he : b * (m * n + H) = a * (l * s + H) ↔
      (b : ℤ) * (m * n + H) = (a : ℤ) * (l * s + H) := by norm_cast
  rw [he]
  constructor <;> intro h <;> linarith only [h]

/-- Without coprimality the comparison creates spurious common cofactors. -/
theorem spurious_match :
    6 * (1 + 1) = 4 * (2 + 1) ∧ ¬ ∃ r : ℕ, 1 + 1 = 4 * r ∧ 2 + 1 = 6 * r := by
  omega

end Chowla.Determinant
