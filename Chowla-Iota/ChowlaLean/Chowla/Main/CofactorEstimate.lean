import Chowla.Arithmetic.DivisorVariance

/-! The real specialization of Paper 11 (1) needed for §9.1.
The analytic estimate is a proposition, never an axiom. -/

open Finset Filter Topology
namespace Chowla
noncomputable section

/-- One signed row. The coefficient λ(d) equals the product of prime signs
on the squarefree band products. -/
def cofactorRow (N h : ℕ) (D : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ d ∈ D, if r ∈ quotientBlock N h d then liouville d * liouville (d * r - h) else 0

def cofactorTest (N h : ℕ) (D : Finset ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Ioc 0 (2 * N + h), γ r * cofactorRow N h D r

def cofactorMass (N h : ℕ) (D : Finset ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (2 * N + h), |cofactorRow N h D r|

theorem test_le_mass (N h : ℕ) (D : Finset ℕ) (γ : ℕ → ℝ) (hg : ∀ r, |γ r| ≤ 1) :
    |cofactorTest N h D γ| ≤ cofactorMass N h D := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg r)

/-- The dual test attains the sum of absolute row sums, including zero rows. -/
theorem sign_test (N h : ℕ) (D : Finset ℕ) :
    ∃ γ : ℕ → ℝ, (∀ r, |γ r| ≤ 1) ∧ cofactorTest N h D γ = cofactorMass N h D := by
  refine ⟨fun r => if 0 ≤ cofactorRow N h D r then 1 else -1, ?_, ?_⟩
  · intro r
    dsimp
    split <;> simp
  · apply sum_congr rfl
    intro r _
    dsimp
    split
    · next hp => rw [one_mul, abs_of_nonneg hp]
    · next hp => rw [neg_one_mul, abs_of_neg (lt_of_not_ge hp)]

theorem single_divisor_identity (N h d : ℕ) (hd : 0 < d) :
    (∑ n ∈ block N, if d ∣ n + h then correlation h n else 0) =
    ∑ r ∈ Ioc 0 (2 * N + h), liouville r *
      (if r ∈ quotientBlock N h d then liouville d * liouville (d * r - h) else 0) := by
  rw [shifted_divisor_sum _ N h d hd]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter]
  have eq : (Ioc 0 (2 * N + h)).filter (· ∈ quotientBlock N h d) = quotientBlock N h d := by
    ext r
    rw [mem_filter, and_iff_right_iff_imp]
    intro hr
    obtain ⟨hr1, hr2⟩ := mem_Ioc.mp hr
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hr1, hr2.trans (Nat.div_le_self _ _)⟩
  rw [eq]
  apply sum_congr rfl
  intro r hr
  have hh := ((mem_quotientBlock hd).mp hr).1
  rw [correlation, Nat.sub_add_cancel (by omega : h ≤ d * r), liouville_mul]
  ring

namespace DivisorFamily

/-- The sign λ(r) tests the real cofactor sum exactly, before any triangle inequality. -/
theorem weighted_identity (A : DivisorFamily) (N h : ℕ) :
    A.weightedSum N h = ∑ T ∈ A.choices, cofactorTest N h (A.products T) liouville := by
  unfold weightedSum
  simp only [weight_by_choice, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [sum_comm]
  unfold cofactorTest cofactorRow
  simp only [mul_sum]
  rw [sum_comm (s := Ioc 0 (2 * N + h))]
  apply sum_congr rfl
  intro d hd
  exact single_divisor_identity N h d (A.positive T hT d hd)

theorem weighted_bound (A : DivisorFamily) (N h : ℕ) :
    |A.weightedSum N h| ≤ ∑ T ∈ A.choices, cofactorMass N h (A.products T) := by
  rw [weighted_identity]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ =>
    test_le_mass _ _ _ _ abs_liouville_le)

end DivisorFamily

/-- Uniformity over the moving choices T at each cutoff. This is the real
    ξ(d) = λ(d) specialization, with an arbitrary bounded real cofactor test. -/
def CofactorEstimate (A : ℕ → DivisorFamily) (h : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ T ∈ (A N).choices,
    ∀ γ : ℕ → ℝ, (∀ r, |γ r| ≤ 1) →
      |cofactorTest N h ((A N).products T) γ| ≤ ε * N

theorem cofactorEstimate_iff (A : ℕ → DivisorFamily) (h : ℕ) :
    CofactorEstimate A h ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ T ∈ (A N).choices,
        cofactorMass N h ((A N).products T) ≤ ε * N := by
  constructor
  · intro est ε hε
    filter_upwards [est ε hε] with N hN
    intro T hT
    obtain ⟨γ, hg, eq⟩ := sign_test N h ((A N).products T)
    rw [← eq]
    exact (le_abs_self _).trans (hN T hT γ hg)
  · intro est ε hε
    filter_upwards [est ε hε] with N hN
    intro T hT γ hg
    exact (test_le_mass N h _ γ hg).trans (hN T hT)

end
end Chowla
