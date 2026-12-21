import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Real.Basic

/-! The real Liouville function. All correlation sums start at one. -/

namespace Chowla

noncomputable def liouville (n : ℕ) : ℝ := ArithmeticFunction.liouville n

@[simp] theorem liouville_zero : liouville 0 = 0 := by
  simp [liouville]

@[simp] theorem liouville_one : liouville 1 = 1 := by
  simp [liouville, ArithmeticFunction.liouville_apply_one]

theorem liouville_mul (a b : ℕ) :
    liouville (a * b) = liouville a * liouville b := by
  simp [liouville, ArithmeticFunction.liouville_apply_mul]

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville, ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]

theorem abs_liouville {n : ℕ} (hn : n ≠ 0) : |liouville n| = 1 := by
  simp [liouville, ArithmeticFunction.liouville_apply hn, abs_pow]

theorem abs_liouville_le (n : ℕ) : |liouville n| ≤ 1 := by
  by_cases h : n = 0
  · simp [h]
  · exact (abs_liouville h).le

noncomputable def correlation (h n : ℕ) : ℝ := liouville n * liouville (n + h)

theorem abs_correlation_le (h n : ℕ) : |correlation h n| ≤ 1 := by
  rw [correlation, abs_mul]
  exact mul_le_one₀ (abs_liouville_le _) (abs_nonneg _) (abs_liouville_le _)

end Chowla
