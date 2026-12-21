import Chowla.Main.ComparisonEstimate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A concrete real comparison kernel for the reduced frequency in (6).
We define it by a sum of interval integrals with multiplicity. Neither
the size bound nor the transfer needs a disjointness convention. -/

open Finset Filter
namespace Chowla.Paper11
noncomputable section

def cutoff : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

theorem cutoff_one {x : ℝ} (hx : |x| ≤ 2) : cutoff x = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using hx)

theorem cutoff_zero {x : ℝ} (hx : 3 ≤ |x|) : cutoff x = 0 :=
  cutoff.zero_of_le_dist (by simpa [Real.dist_eq, cutoff] using hx)

def arc (R u k : ℝ) : ℝ :=
  ∫ θ in (u-R)..(u+R), Real.cos (2*Real.pi*θ*k)

theorem arc_bound {R : ℝ} (hr : 0 ≤ R) (u k : ℝ) : |arc R u k| ≤ 2*R := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u-R) (b := u+R) (C := 1) (f := fun θ => Real.cos (2*Real.pi*θ*k))
    (fun θ _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, one_mul, show u+R-(u-R) = 2*R by ring,
    abs_of_nonneg (by positivity : 0 ≤ 2*R)] at h
  exact h

def arcSum (Q R k : ℝ) : ℝ :=
  ∑ q ∈ Ioc 0 ⌊Q⌋₊, ∑ a ∈ range q with a.Coprime q, arc R ((a : ℝ)/q) k

theorem arcSum_bound {Q R : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R) (k : ℝ) :
    |arcSum Q R k| ≤ Q^2 * (2*R) := by
  unfold arcSum
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _q ∈ Ioc 0 ⌊Q⌋₊, Q * (2*R) := by
      apply sum_le_sum
      intro q hm
      apply (abs_sum_le_sum_abs _ _).trans
      have hcard : (((range q).filter (fun a => a.Coprime q)).card : ℝ) ≤ Q := by
        have h := card_filter_le (range q) (fun a => a.Coprime q)
        rw [card_range] at h
        exact (Nat.le_floor_iff hq).mp (h.trans (mem_Ioc.mp hm).2)
      apply le_trans _ (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*R))
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun _ _ => arc_bound hr _ _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hq) (by positivity)

def det (d e n m : ℕ) : ℤ := (e : ℤ)*n - d*m

/-- At t = -h*j the frequency is j + d - e. Coprime denominators
through floor(L^36) contribute arcs of radius 2*L^36/Y. -/
def arcKernel (h : ℕ) : ComparisonFamily := fun N Y d e n m =>
  let t := det d e n m
  let Q := (Real.log N)^36
  if (h : ℤ) ∣ t then
    cutoff (-(t : ℝ)/(h*Y)) * arcSum Q (2*Q/Y) (-(t : ℝ)/h + d - e)
  else 0

theorem arcKernel_size {N h : ℕ} {Y : ℝ} (hy : 0 < Y) (hl : 4 ≤ Real.log N)
    (d e n m : ℕ) : |arcKernel h N Y d e n m| ≤ (Real.log N)^109/Y := by
  have hp : 0 < Real.log N := by linarith
  unfold arcKernel
  dsimp only
  split
  · rw [abs_mul, abs_of_nonneg cutoff.nonneg]
    apply (mul_le_of_le_one_left (abs_nonneg _) cutoff.le_one).trans
    apply (arcSum_bound (by positivity) (by positivity) _).trans
    calc
      _ = 4*(Real.log N)^108/Y := by ring
      _ ≤ _ := by
        rw [show (Real.log N)^109 = Real.log N * (Real.log N)^108 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) hy.le
  · rw [abs_zero]
    positivity

theorem arcKernel_support {N h d e n m : ℕ} {Y : ℝ} (hh : 0 < h) (hy : 0 < Y)
    (hl : 3 * (h : ℝ) ≤ Real.log N) (hne : arcKernel h N Y d e n m ≠ 0) :
    |(e : ℝ)*n - d*m| ≤ Real.log N * Y := by
  have hlt : |-(det d e n m : ℝ)/(h*Y)| < 3 := by
    by_contra! ha
    apply hne
    simp [arcKernel, cutoff_zero ha]
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (h : ℝ)*Y),
    div_lt_iff₀ (by positivity), ← mul_assoc] at hlt
  unfold det at hlt
  push_cast at hlt
  exact hlt.le.trans (mul_le_mul_of_nonneg_right hl hy.le)

theorem arcKernel_controlled (h : ℕ) (hh : 0 < h) : Controlled (arcKernel h) := by
  intro j _ c _ _
  filter_upwards [log_cutoff.eventually (eventually_ge_atTop 4),
    log_cutoff.eventually (eventually_ge_atTop (3 * (h : ℝ)))] with N hl hh'
  intro T _ a _ b _ d _ e _ n _ m _
  exact ⟨arcKernel_size (scale_pos c a) hl d e n m, arcKernel_support hh (scale_pos c a) hh'⟩

/-- Remaining analytic obligations on a fixed, explicitly defined kernel. -/
theorem twoPointChowla_of_arcs
    (major_bound : ∀ h : ℕ, 0 < h → MajorEstimate (arcKernel h))
    (minor_bound : ∀ h : ℕ, 0 < h → MinorEstimate h (arcKernel h)) :
    Chowla.TwoPointChowla :=
  twoPointChowla_of_comparison arcKernel arcKernel_controlled major_bound minor_bound

end
end Chowla.Paper11
