import Chowla.Analysis.BoxTest

/-! Paper 11 (5) with slack implies (3), then (1), then ordinary two-point
Chowla. No analytic bound on the individual boxes is assumed implicitly. -/

open Finset Filter
namespace Chowla.Paper11
open Extraction
noncomputable section

/-- A sufficient version of (5) on a fixed mesh. The implicit constant
and the comparison of X with N are absorbed into the weaker exponent 8. -/
def BoxEstimate (h : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ c : ℝ, 0 < c → Real.exp c < 2 → ∀ᶠ N : ℕ in atTop,
    ∀ T ∈ (selected N).choices, ∀ a ∈ bins N c, ∀ b ∈ bins N c,
    boxEnergy N h c (products N T) (primes N j) a b ≤ N * scale c a / (Real.log N)^8

private theorem per_box {x n y L Q : ℝ} (hn : 0 ≤ n) (hy : 0 < y) (hl : 0 < L)
    (ha : x^2 ≤ (3*n/y) * Q) (hb : Q ≤ n*y / L^8) :
    |x| ≤ 2*n/L^4 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply ha.trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3*n/y)).trans
  field_simp
  nlinarith [sq_nonneg n]

theorem bins_card {N : ℕ} {c : ℝ} (hc : 0 < c) (hl : 1 ≤ Real.log N) :
    ((bins N c).card : ℝ) ≤ (1/c + 1) * Real.log N := by
  have h := Nat.floor_le (div_nonneg (zero_le_one.trans hl) hc.le)
  rw [bins, card_range, bin, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

private theorem total_boxes {n L t C k : ℝ} (hn : 0 ≤ n) (hl : 1 ≤ L)
    (ht : 0 < t) (hk : 0 ≤ k) (hu : k ≤ C*L) (hb : 2*C^2/t ≤ L) :
    k * (k * (2*n/L^4)) ≤ t*n := by
  have hp : 0 < L := by linarith
  have ha : 2*C^2 ≤ L^2*t := ((div_le_iff₀ ht).mp hb).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) ht.le)
  rw [← mul_assoc, ← sq]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hu 2)
    (by positivity : 0 ≤ 2*n/L^4)).trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ L^2*n)]

theorem eventual_support (K j : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∀ p ∈ primes N j, 0 < p ∧ p ≤ N) ∧
      ∀ T ∈ (family K N).choices, ∀ d ∈ products N T, 0 < d ∧ d ≤ N := by
  filter_upwards [eventual_separation K 0, eventually_gt_atTop 0,
    log_cutoff.eventually (eventually_ge_atTop 0)] with N hs hn hl
  have hu : Real.exp (level N 0) ≤ N := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    simp only [level, pow_zero, mul_one]
    linarith
  constructor
  · intro p hp
    exact ⟨(mem_primes.mp hp).2.pos, by exact_mod_cast (mem_primes.mp hp).1.2.trans hu⟩
  · intro T ht d hd
    exact ⟨products_pos hd, by exact_mod_cast (hs T ht d hd).trans hu⟩

theorem kept_of_boxes {h : ℕ} (hb : BoxEstimate h) {j : ℕ} (hj : 0 < j)
    {c : ℝ} (hc : 0 < c) (he : Real.exp c < 2) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, ∀ T ∈ (selected N).choices, ∀ γ : ℕ → ℝ, (∀ r, |γ r| ≤ 1) →
      |keptTest N h c (products N T) (primes N j) γ| ≤ t * N := by
  filter_upwards [hb j hj c hc he, eventual_support 1024 j, eventually_ge_atTop h,
    log_cutoff.eventually (eventually_ge_atTop 1),
    log_cutoff.eventually (eventually_ge_atTop (2*(1/c+1)^2/t))] with N hyp hs hh hl hu
  intro T ht' γ hg
  have hd := hs.2 T ht'
  rw [box_partition N h hc hd hs.1 γ]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a ∈ bins N c, ∑ _b ∈ bins N c, 2*(N : ℝ)/(Real.log N)^4 := by
      apply sum_le_sum
      intro a ha
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b hm
      exact per_box (by positivity) (scale_pos c a) (zero_lt_one.trans_le hl)
        (box_cauchy hh hc (fun d m => (hd d m).1) (fun p m => (hs.1 p m).1) a b γ hg)
        (hyp T ht' a ha b hm)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact total_boxes (by positivity) hl ht (by positivity) (bins_card hc hl) hu

theorem extracted_of_boxes {h : ℕ} (hb : BoxEstimate h) : ExtractedEstimate h := by
  intro j hj t ht
  obtain ⟨c,hc,he,hedge⟩ := exists_mesh 1024 j (half_pos ht)
  filter_upwards [hedge, kept_of_boxes hb hj hc he (half_pos ht)] with N ha hu
  intro T ht' γ hg
  have he' := ha T ht' h γ hg
  have hk := hu T ht' γ hg
  have combine (x y : ℝ) (a : |x-y| ≤ t/2 * N) (b : |y| ≤ t/2 * N) : |x| ≤ t*N := by
    have hx := abs_add_le (x-y) y
    rw [sub_add_cancel] at hx
    linarith only [hx, a, b]
  exact combine _ _ he' hk

theorem twoPointChowla_of_boxes (hb : ∀ h : ℕ, 0 < h → BoxEstimate h) :
    Chowla.TwoPointChowla :=
  twoPointChowla_of_extracted fun h hh => extracted_of_boxes (hb h hh)

end
end Chowla.Paper11
