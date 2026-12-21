import Chowla.Main.BoxEstimate
import Chowla.Determinant.PairBounds

/-! Paper 11 (7) implies (5) once the two analytic bounds hold for the
same kernel. In particular the shared-factor error is not a hypothesis. -/

open Finset Filter
namespace Chowla.Paper11
noncomputable section

/-- Uniformly over both bins and the eligible choices, for each fixed
extraction exponent and fixed logarithmic mesh. Empty boxes are included. -/
def OnBoxes (P : ℕ → ℝ → Finset ℕ → (ℕ → ℝ) → Prop) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ c : ℝ, 0 < c → Real.exp c < 2 → ∀ᶠ N : ℕ in atTop,
    ∀ T ∈ (selected N).choices, ∀ a ∈ bins N c, ∀ b ∈ bins N c,
      P N (scale c a) (slice (products N T) c a) (kept N c (slice (primes N j) c b))

abbrev ComparisonFamily := ℕ → ℝ → Kernel

def allowance (N : ℕ) (Y : ℝ) : ℝ := N * Y / (Real.log N)^8 / 3

def Controlled (C : ComparisonFamily) : Prop :=
  OnBoxes fun N Y D _ => KernelControl N D Y (Real.log N) (C N Y)

def MajorEstimate (C : ComparisonFamily) : Prop :=
  OnBoxes fun N Y D w => |major N D w (C N Y)| ≤ allowance N Y

def MinorEstimate (h : ℕ) (C : ComparisonFamily) : Prop :=
  OnBoxes fun N Y D w => |minor N h D w (C N Y)| ≤ allowance N Y

private theorem absorb {k n y L F f : ℝ} (hn : 0 ≤ n) (hy : 0 < y)
    (hl : 0 < L) (hf : 0 < f) (h : 72*k*F^2 * L^118 ≤ f) :
    24*k*n*y*F^2*L^110/f ≤ n*y/L^8/3 := by
  rw [div_le_iff₀ hf, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hn hy.le)]

theorem small_correction (h : ℕ) {C : ComparisonFamily} (hc : Controlled C) :
    OnBoxes fun N Y D w => |correction N h D w (C N Y)| ≤ allowance N Y := by
  intro j hj c hp he
  filter_upwards [hc j hj c hp he, eventually_ge_atTop h, eventually_ge_atTop 2,
    log_cutoff.eventually (eventually_ge_atTop 1),
    eventual_primeFloor (72*(1024 : ℝ)*factorBound j ^ 2) 118]
    with N hcontrol hh hn hl hu
  intro T ht a ha b hb
  have hs : T.card = 1024 := (mem_powersetCard.mp ht).2
  apply (correction_bound hh hl hp he (factorBound_pos j).le
    (fun _ hm => coeff_bound j c b hn hm) (hcontrol T ht a ha b hb)).trans
  rw [hs]
  apply absorb (by positivity) (scale_pos _ _) (zero_lt_one.trans_le hl) (primeFloor_pos _)
  exact_mod_cast hu

theorem boxes_of_comparison {h : ℕ} {C : ComparisonFamily} (hc : Controlled C)
    (ha : MajorEstimate C) (hb : MinorEstimate h C) : BoxEstimate h := by
  intro j hj c hp he
  filter_upwards [ha j hj c hp he, hb j hj c hp he, small_correction h hc j hj c hp he]
    with N hmajor hminor herr
  intro T ht a h1 b h2
  have hd : ∀ d ∈ products N T, 0 < d := fun _ hm => products_pos hm
  have hpr : ∀ p ∈ primes N j, 0 < p := fun _ hm => (mem_primes.mp hm).2.pos
  have hD : ∀ d ∈ slice (products N T) c a, 0 < d := fun d hm => hd d (mem_filter.mp hm).1
  rw [box_joint hp hd hpr, comparison N h _ hD _ (C N (scale c a))]
  have hm := (le_abs_self _).trans (hmajor T ht a h1 b h2)
  have hn := (le_abs_self _).trans (hminor T ht a h1 b h2)
  have hr := (le_abs_self _).trans (herr T ht a h1 b h2)
  unfold allowance at hm hn hr
  linarith only [hm,hn,hr]

/-- A single comparison family per shift must work in both bounds. -/
theorem twoPointChowla_of_comparison
    (C : ℕ → ComparisonFamily)
    (control : ∀ h : ℕ, 0 < h → Controlled (C h))
    (major_bound : ∀ h : ℕ, 0 < h → MajorEstimate (C h))
    (minor_bound : ∀ h : ℕ, 0 < h → MinorEstimate h (C h)) :
    Chowla.TwoPointChowla :=
  twoPointChowla_of_boxes fun h hh =>
    boxes_of_comparison (control h hh) (major_bound h hh) (minor_bound h hh)

end
end Chowla.Paper11
