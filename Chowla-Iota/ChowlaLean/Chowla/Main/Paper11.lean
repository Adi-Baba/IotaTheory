import Chowla.Main.TwoPointChowla
import Chowla.Arithmetic.PrimeMass
import Chowla.Arithmetic.Budget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Concrete specialization of the transfer to the moving prime bands
    of Paper 11. The remaining uniform row estimate is visible in the final type. -/

open Finset Filter Topology
namespace Chowla.Paper11
noncomputable section

theorem log_cutoff : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Every fixed number K of band indices eventually fits below the cap. -/
theorem enough_indices (K : ℕ) : ∀ᶠ N : ℕ in atTop, K ≤ (eligible N).card := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp log_cutoff
  filter_upwards [log_cutoff.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (8 * (64 : ℝ)^K))] with N hN hlarge
  rw [← card_range K]
  apply card_le_card
  intro i hi
  rw [mem_eligible hN, width, ← mul_assoc]
  have hiK : i ≤ K := (mem_range.mp hi).le
  have hpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hN
  have hpow : 8 * (64 : ℝ)^i ≤ (Real.log N) ^ ((1 : ℝ) / 6) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hiK)
      (by norm_num : (0 : ℝ) ≤ 8)).trans hlarge
  apply (mul_le_mul_of_nonneg_right hpow
      (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 12)).le).trans
  rw [← Real.rpow_add hpos, show (1 : ℝ) / 6 + 1 / 12 = 1 / 4 by norm_num]

def BandLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ i ∈ eligible N, c ≤ bandMass N i

theorem eventual_band_bounds :
    ∀ᶠ N : ℕ in atTop, ∀ i, 1 / 16 ≤ bandMass N i ∧ bandMass N i ≤ 16 := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp log_cutoff
  filter_upwards [hg.eventually (eventually_ge_atTop 8)] with N hN
  intro i
  apply band_mass_bounds
  have hpow : (1 : ℝ) ≤ 64 ^ i := one_le_pow₀ (by norm_num)
  have hlog : 8 ≤ (Real.log N) ^ ((1 : ℝ) / 12) := hN
  exact hlog.trans (le_mul_of_one_le_left (by linarith) hpow)

theorem bandLower : BandLower := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  filter_upwards [eventual_band_bounds] with N hN
  exact fun i _ => (hN i).1

theorem mass_of_bandLower (K : ℕ) (lower : BandLower) : MassLowerBound (family K) := by
  obtain ⟨c, hc, hband⟩ := lower
  refine ⟨c ^ K, pow_pos hc _, ?_⟩
  filter_upwards [log_cutoff.eventually (eventually_ge_atTop 1),
    enough_indices K, hband] with N hN hK hb
  have hn : 0 < (family K N).choices.card := card_pos.mpr (powersetCard_nonempty.mpr hK)
  have h := family_mass_lower (K := K) hN hc hb
  exact ⟨lt_of_lt_of_le (by positivity) h, h⟩

/-- Paper 10 (8)–(11) for all fixed positive K. The upper bound from
    Budget.lean is uniform in h. -/
theorem budget_tendsTo_zero {K : ℕ} (hk : 0 < K) :
    Tendsto (fun N => (family K N).varianceBudget N) atTop (𝓝 0) := by
  obtain ⟨c, hc, lower⟩ := mass_of_bandLower K bandLower
  have hB : Tendsto (fun N => ((eligible N).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr enough_indices)
  have hhalf : Tendsto (fun N : ℕ => Real.exp (Real.log N / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (log_cutoff.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hsum := (tendsto_const_nhds (x := (K : ℝ)^2 * 17^K / c) |>.div_atTop hB).add
    (tendsto_const_nhds (x := (4 : ℝ)) |>.div_atTop hhalf)
  rw [add_zero] at hsum
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp log_cutoff
  refine squeeze_zero' ?_ ?_ hsum
  · apply Eventually.of_forall
    intro N
    apply le_trans _ ((family K N).relativeVariance_le N 0)
    exact div_nonneg ((family K N).variance_nonneg _ _) (by positivity)
  · filter_upwards [eventually_gt_atTop 0, log_cutoff.eventually (eventually_ge_atTop 1),
      enough_indices K, hg.eventually (eventually_ge_atTop (4 * (K : ℝ))),
      eventual_band_bounds, lower] with N hn hlog hnum hcut hu hl
    exact budget_bound hk hn hlog (hk.trans_le hnum) hcut (fun i => (hu i).2) hc hl.1 hl.2

/-- Paper 11 (1) specialized to an absolute row sum, with no coefficient
    on the divisors. The finite r range includes every contributing pair. -/
def rowMass (N h : ℕ) (T : Choice) : ℝ :=
  ∑ r ∈ Ioc 0 (2 * N + h),
    |∑ d ∈ products N T, if N + h < d * r ∧ d * r ≤ 2 * N + h
        then liouville (d * r - h) else 0|

theorem rowMass_eq {N : ℕ} (h : ℕ) {T : Choice} (hT : T ∈ (selected N).choices) :
    rowMass N h T = cofactorMass N h ((selected N).products T) := by
  unfold rowMass cofactorMass cofactorRow
  apply sum_congr rfl
  intro r _
  congr 1
  apply sum_congr rfl
  intro d hd
  simp only [mem_quotientBlock (products_pos hd), selected_sign hT hd, one_mul]

def UniformRows (h : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ T ∈ (eligible N).powersetCard 1024,
    rowMass N h T ≤ ε * N

theorem uniformRows_iff (h : ℕ) : UniformRows h ↔ CofactorEstimate selected h := by
  rw [cofactorEstimate_iff]
  constructor
  · intro hw ε he
    filter_upwards [hw ε he] with N hn
    intro T hT
    rw [← rowMass_eq h hT]
    exact hn T hT
  · intro hw ε he
    filter_upwards [hw ε he] with N hn
    intro T hT
    rw [rowMass_eq h (N := N) (T := T) hT]
    exact hn T hT

/-- Conditional theorem for the concrete K = 1024 family. -/
theorem twoPointChowla (cancellation : ∀ h : ℕ, 0 < h → UniformRows h) :
    Chowla.TwoPointChowla :=
  twoPointChowla_of_budget (A := selected) (mass_of_bandLower 1024 bandLower)
    (budget_tendsTo_zero (K := 1024) (by decide))
    fun h hh => (uniformRows_iff h).mp (cancellation h hh)

end
end Chowla.Paper11
