import Chowla.Foundations.Liouville
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Ordinary averages on (0,N] and the dyadic-to-prefix step in Paper 11 §9.1. -/

open Finset Filter Topology
namespace Chowla
noncomputable section

def prefixSum (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, f n

def block (N : ℕ) := Ioc N (2 * N)

def dyadicMean (f : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ block N, f n) / N

/-- The ordinary discrete Iota limit, with denominator N. -/
def HasDiscreteIota (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun N : ℕ => prefixSum f N / N) atTop (𝓝 a)

/-- Ordinary two-point Liouville Chowla, for every fixed positive shift. -/
def TwoPointChowla : Prop :=
  ∀ h : ℕ, 0 < h → HasDiscreteIota (correlation h) 0

@[simp] theorem card_block (N : ℕ) : (block N).card = N := by
  rw [block, Nat.card_Ioc]
  omega

theorem abs_sum_interval_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (a b : ℕ) :
    |∑ n ∈ Ioc a b, f n| ≤ ((b - a : ℕ) : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [Nat.card_Ioc] using sum_le_sum (s := Ioc a b) (fun n _ => hf n)

/-- A single halving loses at most one endpoint, even for odd N. -/
theorem halve_prefix (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N : ℕ) :
    |prefixSum f N| ≤ |prefixSum f (N / 2)| +
       |∑ n ∈ block (N / 2), f n| + 1 := by
  let m := N / 2
  have ha : prefixSum f N = (prefixSum f m + ∑ n ∈ block m, f n) +
      ∑ n ∈ Ioc (2 * m) N, f n := by
    unfold prefixSum block
    rw [sum_Ioc_consecutive f (Nat.zero_le m) (by omega : m ≤ 2 * m),
        sum_Ioc_consecutive f (Nat.zero_le _) (by dsimp [m]; omega : 2 * m ≤ N)]
  have ht : |∑ n ∈ Ioc (2 * m) N, f n| ≤ 1 := by
    refine (abs_sum_interval_le f hf _ _).trans ?_
    exact_mod_cast (show N - 2 * m ≤ 1 by dsimp [m]; omega)
  rw [ha]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ht)

/-- A fixed intercept absorbs the finite initial segment in the halving induction. -/
theorem prefix_intercept (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (hd : Tendsto (dyadicMean f) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ N : ℕ, |prefixSum f N| ≤ C + δ * N := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hd) (δ / 2) (by positivity))
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  let B := M + K + 1
  refine ⟨((2 * B : ℕ) : ℝ), ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N < 2 * B
    · have b := abs_sum_interval_le f hf 0 N
      rw [Nat.sub_zero] at b
      exact b.trans ((Nat.cast_le.mpr hsmall.le).trans (le_add_of_nonneg_right (by positivity)))
    let m := N / 2
    have hm : B ≤ m := by dsimp [m]; omega
    have hm0 : 0 < m := by dsimp [B] at hm; omega
    have hmN : m < N := by dsimp [m] at *; omega
    have hbound := hM m (by dsimp [B] at hm; omega)
    rw [Real.dist_eq, sub_zero, dyadicMean, abs_div, Nat.abs_cast] at hbound
    have hsum := (div_lt_iff₀ (by positivity : (0 : ℝ) < m)).mp hbound
    have hkm : (K : ℝ) ≤ m := Nat.cast_le.mpr (by dsimp [B] at hm; omega)
    have hone := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hK hkm)
    have htwo : (2 : ℝ) * m ≤ N := by exact_mod_cast (show 2 * m ≤ N by dsimp [m]; omega)
    refine (halve_prefix f hf N).trans ?_
    change |prefixSum f m| + |∑ n ∈ block m, f n| + 1 ≤ _
    linarith only [ih m hmN, hsum, hone, mul_le_mul_of_nonneg_left htwo hδ.le]

theorem iota_of_dyadic (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (hd : Tendsto (dyadicMean f) atTop (𝓝 0)) : HasDiscreteIota f 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC⟩ := prefix_intercept f hf hd (show 0 < ε / 2 by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (C / (ε / 2))
  filter_upwards [eventually_ge_atTop (K + 1)] with N hN
  have hpos : 0 < N := by omega
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
  have hkn : (K : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  have h := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (lt_of_lt_of_le hK hkn)
  linarith only [h, hC N]

end
end Chowla
