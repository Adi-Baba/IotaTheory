import Chowla.Arithmetic.DivisorVariance

/-! Paper 10 (8). The finite variance bound uses all ordered pairs of
tagged divisors, including the diagonal and repeated products. -/

open Finset
namespace Chowla
noncomputable section

def hits (N h d : ℕ) : ℝ := ∑ n ∈ block N, if d ∣ n + h then (1 : ℝ) else 0

private theorem floor_bounds (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) * (d : ℝ)⁻¹ - 1 ≤ ((a / d : ℕ) : ℝ) ∧
      ((a / d : ℕ) : ℝ) ≤ (a : ℝ) * (d : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < d := by positivity
  rw [← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ hp, le_div_iff₀ hp, add_mul, one_mul]
  constructor
  · exact_mod_cast (Nat.lt_div_mul_add (a := a) hd).le
  · exact_mod_cast Nat.div_mul_le_self a d

theorem hits_bounds (N h d : ℕ) (hd : 0 < d) :
    N * (d : ℝ)⁻¹ - 1 ≤ hits N h d ∧ hits N h d ≤ N * (d : ℝ)⁻¹ + 1 := by
  have hi := floor_bounds (2 * N + h) d hd
  have lo := floor_bounds (N + h) d hd
  rw [hits, shifted_divisor_count N h d hd]
  push_cast at hi lo
  constructor <;> linarith

namespace DivisorFamily

def pairMass (A : DivisorFamily) : ℝ :=
  ∑ z ∈ A.tags, ∑ w ∈ A.tags, ((Nat.lcm z.2 w.2 : ℕ) : ℝ)⁻¹

def overlap (A : DivisorFamily) : ℝ := A.pairMass - A.mass ^ 2

theorem overlap_eq (A : DivisorFamily) :
    A.overlap = ∑ z ∈ A.tags, ∑ w ∈ A.tags,
      (((Nat.lcm z.2 w.2 : ℕ) : ℝ)⁻¹ - (z.2 : ℝ)⁻¹ * (w.2 : ℝ)⁻¹) := by
  unfold overlap pairMass mass
  rw [sq, sum_mul_sum]
  simp only [sum_sub_distrib]

theorem coprime_contribution {d e : ℕ} (hc : Nat.Coprime d e) :
    ((Nat.lcm d e : ℕ) : ℝ)⁻¹ - (d : ℝ)⁻¹ * (e : ℝ)⁻¹ = 0 := by
  simp [hc.lcm_eq_mul, mul_comm]

theorem weight_sum_lower (A : DivisorFamily) (N h : ℕ) :
    (N : ℝ) * A.mass - A.tags.card ≤ ∑ n ∈ block N, A.weight (n + h) := by
  unfold weight mass
  rw [sum_comm, mul_sum]
  have hle := sum_le_sum (s := A.tags) (fun z hz => (hits_bounds N h z.2 (pos hz)).1)
  rw [sum_sub_distrib] at hle
  simpa only [hits, sum_const, nsmul_eq_mul, mul_one] using hle

theorem weight_square_sum (A : DivisorFamily) (N h : ℕ) :
    (∑ n ∈ block N, A.weight (n + h) ^ 2) =
      ∑ z ∈ A.tags, ∑ w ∈ A.tags, hits N h (Nat.lcm z.2 w.2) := by
  unfold weight hits
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro n _
  by_cases h₁ : z.2 ∣ n + h <;> by_cases h₂ : w.2 ∣ n + h <;>
    simp [Nat.lcm_dvd_iff, h₁, h₂]

theorem weight_sum_upper (A : DivisorFamily) (N h : ℕ) :
    (∑ n ∈ block N, A.weight (n + h) ^ 2) ≤
       (N : ℝ) * A.pairMass + (A.tags.card : ℝ) ^ 2 := by
  rw [weight_square_sum]
  have hle := sum_le_sum (s := A.tags) (fun z hz =>
    sum_le_sum (s := A.tags) (fun w hw =>
      (hits_bounds N h _ (Nat.lcm_pos (pos hz) (pos hw))).2))
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hle
  simpa only [pairMass, sq] using hle

theorem variance_bound (A : DivisorFamily) (N h : ℕ) :
    A.variance N h ≤ N * A.overlap + ((A.tags.card : ℝ) + A.mass) ^ 2 := by
  have expand : A.variance N h = (∑ n ∈ block N, A.weight (n + h) ^ 2) -
      2 * (∑ n ∈ block N, A.weight (n + h)) * A.mass + N * A.mass ^ 2 := by
    simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_block, nsmul_eq_mul]
  rw [expand, overlap]
  have he := mul_le_mul_of_nonneg_right (A.weight_sum_lower N h) A.mass_nonneg
  linarith only [he, A.weight_sum_upper N h, sq_nonneg A.mass]

/-- A numerical upper bound depending only on the divisors, independent of h. -/
def varianceBudget (A : DivisorFamily) (N : ℕ) : ℝ :=
  (N * A.overlap + ((A.tags.card : ℝ) + A.mass) ^ 2) / (N * A.mass ^ 2)

theorem relativeVariance_le (A : DivisorFamily) (N h : ℕ) :
    A.relativeVariance N h ≤ A.varianceBudget N :=
  div_le_div_of_nonneg_right (A.variance_bound _ _) (by positivity)

end DivisorFamily
end
end Chowla
