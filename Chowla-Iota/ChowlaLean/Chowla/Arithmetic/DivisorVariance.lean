import Chowla.Arithmetic.PrimeBands

/-! Shifted divisibility and the Cauchy–Schwarz transfer in Papers 10 and 11. -/

open Finset
namespace Chowla
noncomputable section

def quotientBlock (N h d : ℕ) : Finset ℕ := Ioc ((N + h) / d) ((2 * N + h) / d)

theorem mem_quotientBlock {N h d r : ℕ} (hd : 0 < d) :
    r ∈ quotientBlock N h d ↔ N + h < d * r ∧ d * r ≤ 2 * N + h := by
  rw [quotientBlock, mem_Ioc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd,
      Nat.mul_comm r d]

/-- Exact substitution n = dr - h, even at the two incomplete endpoints. -/
theorem shifted_divisor_sum (f : ℕ → ℝ) (N h d : ℕ) (hd : 0 < d) :
    (∑ n ∈ block N, if d ∣ n + h then f n else 0) =
      ∑ r ∈ quotientBlock N h d, f (d * r - h) := by
  rw [← sum_filter]
  refine sum_bij' (fun n _ => (n + h) / d) (fun r _ => d * r - h) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    rw [mem_quotientBlock hd, Nat.mul_div_cancel' hdvd]
    omega
  · intro r hr
    obtain ⟨hl, hu⟩ := (mem_quotientBlock hd).mp hr
    refine mem_filter.mpr ⟨mem_Ioc.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega : h ≤ d * r)]
    exact dvd_mul_right _ _
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2, Nat.add_sub_cancel]
  · intro r hr
    have hh := ((mem_quotientBlock hd).mp hr).1
    rw [Nat.sub_add_cancel (by omega : h ≤ d * r), Nat.mul_div_cancel_left _ hd]
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2, Nat.add_sub_cancel]

theorem shifted_divisor_count (N h d : ℕ) (hd : 0 < d) :
    (∑ n ∈ block N, if d ∣ n + h then (1 : ℝ) else 0) =
      (((2 * N + h) / d : ℕ) : ℝ) - (((N + h) / d : ℕ) : ℝ) := by
  rw [shifted_divisor_sum (fun _ => 1) N h d hd]
  simp [quotientBlock, Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right (by omega :
    N + h ≤ 2 * N + h) : (N + h) / d ≤ (2 * N + h) / d)]

namespace DivisorFamily

def variance (A : DivisorFamily) (N h : ℕ) : ℝ :=
  ∑ n ∈ block N, (A.weight (n + h) - A.mass) ^ 2

def relativeVariance (A : DivisorFamily) (N h : ℕ) : ℝ :=
  A.variance N h / ((N : ℝ) * A.mass ^ 2)

def weightedSum (A : DivisorFamily) (N h : ℕ) : ℝ :=
  ∑ n ∈ block N, correlation h n * A.weight (n + h)

theorem variance_nonneg (A : DivisorFamily) (N h : ℕ) : 0 ≤ A.variance N h :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The signed weighted correlation differs from V times the raw sum by
    at most the Cauchy–Schwarz error. -/
theorem error_sq (A : DivisorFamily) (N h : ℕ) :
    (A.weightedSum N h - (∑ n ∈ block N, correlation h n) * A.mass) ^ 2 ≤
      (N : ℝ) * A.variance N h := by
  have hdiag : ∑ n ∈ block N, (correlation h n) ^ 2 ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ block N, (1 : ℝ) := by
        apply sum_le_sum
        intro n _
        have hb := abs_correlation_le h n
        nlinarith [sq_abs (correlation h n), abs_nonneg (correlation h n)]
      _ = _ := by simp
  unfold weightedSum
  rw [sum_mul, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact (sum_mul_sq_le_sq_mul_sq (block N) (correlation h)
    (fun n => A.weight (n + h) - A.mass)).trans
      (mul_le_mul_of_nonneg_right hdiag (A.variance_nonneg N h))

theorem dyadic_bound (A : DivisorFamily) (N h : ℕ) (hn : 0 < N) (hv : 0 < A.mass) :
    |dyadicMean (correlation h) N| ≤
      |A.weightedSum N h| / (N * A.mass) + Real.sqrt (A.relativeVariance N h) := by
  have hn' : (0 : ℝ) < N := by positivity
  have hp : (0 : ℝ) < N * A.mass := mul_pos hn' hv
  let W := A.weightedSum N h
  let S := ∑ n ∈ block N, correlation h n
  have err : |W / (N * A.mass) - S / N| ≤ Real.sqrt (A.relativeVariance N h) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, show W / (N * A.mass) - S / N =
        (W - S * A.mass) / (N * A.mass) by field_simp, div_pow, relativeVariance]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (by positivity)).mpr
    calc
      _ ≤ (N * A.variance N h) * (N * A.mass ^ 2) :=
        mul_le_mul_of_nonneg_right (A.error_sq N h) (by positivity)
      _ = _ := by ring
  change |S / N| ≤ |W| / (N * A.mass) + _
  have tri := abs_sub_le (S / N) (W / (N * A.mass)) 0
  rw [sub_zero, sub_zero, abs_sub_comm, abs_div W, abs_of_pos hp] at tri
  exact tri.trans (by linarith)

end DivisorFamily
end
end Chowla
