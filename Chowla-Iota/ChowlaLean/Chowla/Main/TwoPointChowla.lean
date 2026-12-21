import Chowla.Main.CofactorEstimate
import Chowla.Arithmetic.Overlap

/-! Paper 11 §9.1, conditional on explicit estimates for the moving families. -/

open Finset Filter Topology
namespace Chowla
noncomputable section

/-- Eventual nonempty support, with reciprocal mass bounded below per choice. -/
def MassLowerBound (A : ℕ → DivisorFamily) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    0 < (A N).mass ∧ c * ((A N).choices.card : ℝ) ≤ (A N).mass

def SmallVariance (A : ℕ → DivisorFamily) (h : ℕ) : Prop :=
  Tendsto (fun N => (A N).relativeVariance N h) atTop (𝓝 0)

/-- Normalize the sum over the growing number of choices. The same c works
    for all sufficiently large N, independently of the analytic tolerance. -/
theorem weighted_tendsTo_zero {A : ℕ → DivisorFamily} {h : ℕ}
    (mass : MassLowerBound A) (est : CofactorEstimate A h) :
    Tendsto (fun N : ℕ => |(A N).weightedSum N h| / (N * (A N).mass)) atTop (𝓝 0) := by
  obtain ⟨c, hc, lower⟩ := mass
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have rows := (cofactorEstimate_iff A h).mp est (ε / 2 * c) (by positivity)
  filter_upwards [eventually_gt_atTop 0, lower, rows] with N hn hl hr
  obtain ⟨hv, hcV⟩ := hl
  have hp : 0 < (N : ℝ) * (A N).mass := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hp.le)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ T ∈ (A N).choices, cofactorMass N h ((A N).products T) :=
        (A N).weighted_bound N h
    _ ≤ ∑ _T ∈ (A N).choices, ε / 2 * c * N := sum_le_sum hr
    _ = ε / 2 * N * (c * ((A N).choices.card : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ε / 2 * N * (A N).mass := mul_le_mul_of_nonneg_left hcV (by positivity)
    _ = _ := by ring

theorem dyadic_of_cofactor {A : ℕ → DivisorFamily} {h : ℕ}
    (mass : MassLowerBound A) (variance : SmallVariance A h)
    (est : CofactorEstimate A h) :
    Tendsto (dyadicMean (correlation h)) atTop (𝓝 0) := by
  have hw := weighted_tendsTo_zero mass est
  unfold SmallVariance at variance
  have hlim := hw.add variance.sqrt
  rw [Real.sqrt_zero, add_zero] at hlim
  obtain ⟨_, _, lower⟩ := mass
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0, lower] with N hn hl
  exact (A N).dyadic_bound N h hn hl.1

theorem iota_of_cofactor {A : ℕ → DivisorFamily} {h : ℕ}
    (mass : MassLowerBound A) (variance : SmallVariance A h)
    (est : CofactorEstimate A h) : HasDiscreteIota (correlation h) 0 :=
  iota_of_dyadic _ (abs_correlation_le h) (dyadic_of_cofactor mass variance est)

/-- Conditional transfer. The family may be chosen separately for each fixed shift. -/
theorem twoPointChowla_of_estimates
    (inputs : ∀ h : ℕ, 0 < h → ∃ A : ℕ → DivisorFamily,
      MassLowerBound A ∧ SmallVariance A h ∧ CofactorEstimate A h) :
    TwoPointChowla := by
  intro h hh
  obtain ⟨A, mass, variance, est⟩ := inputs h hh
  exact iota_of_cofactor mass variance est

/-- Paper 10 (8) gives a shift-independent sufficient condition for the variance input. -/
theorem smallVariance_of_budget {A : ℕ → DivisorFamily}
    (budget : Tendsto (fun N => (A N).varianceBudget N) atTop (𝓝 0)) (h : ℕ) :
    SmallVariance A h := by
  unfold SmallVariance
  refine squeeze_zero' ?_ (Eventually.of_forall fun N => (A N).relativeVariance_le N h) budget
  exact Eventually.of_forall fun N =>
    div_nonneg ((A N).variance_nonneg N h) (by positivity)

/-- Only the cofactor input here depends on h. No asymptotic is postulated. -/
theorem twoPointChowla_of_budget {A : ℕ → DivisorFamily}
    (mass : MassLowerBound A)
    (budget : Tendsto (fun N => (A N).varianceBudget N) atTop (𝓝 0))
    (est : ∀ h : ℕ, 0 < h → CofactorEstimate A h) : TwoPointChowla :=
  fun h hh => iota_of_cofactor mass (smallVariance_of_budget budget h) (est h hh)

end
end Chowla
