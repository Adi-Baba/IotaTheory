import Chowla.Arithmetic.PrimeExtraction
import Chowla.Arithmetic.Overlap
import Mathlib.Data.Nat.ChineseRemainder

/-! Paper 11 (2), with an explicit two-sided error for a finite prime set.
There is no coprimality requirement between the shift and the divisor. -/

open Finset
namespace Chowla.Extraction
noncomputable section

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P :=
  sum_nonneg fun _ _ => by positivity

def count (N h d j : ℕ) : ℝ :=
  ∑ r ∈ quotientBlock N h d, if j ∣ d * r - h then (1 : ℝ) else 0

theorem count_eq_hits (N h : ℕ) {d j : ℕ} (hd : 0 < d) (hc : d.Coprime j) :
    count N h d j = hits N (Nat.chineseRemainder hc h 0).val (d * j) := by
  let k := Nat.chineseRemainder hc h 0
  unfold count hits
  rw [← shifted_divisor_sum (fun n => if j ∣ n then (1 : ℝ) else 0) N h d hd]
  apply sum_congr rfl
  intro n _
  have eq : d * j ∣ n + k.val ↔ d ∣ n + h ∧ j ∣ n := by
    have a := (k.property.1.add_left n).dvd_iff (dvd_refl d)
    have b := (k.property.2.add_left n).dvd_iff (dvd_refl j)
    rw [Nat.add_zero] at b
    rw [← hc.lcm_eq_mul, Nat.lcm_dvd_iff, a, b]
  change _ = if d * j ∣ n + k.val then _ else _
  simp only [eq, ite_and]

theorem count_error (N h : ℕ) {d j : ℕ} (hd : 0 < d) (hj : 0 < j) (hc : d.Coprime j) :
    |count N h d j - ((N : ℝ) * (d : ℝ)⁻¹) * (j : ℝ)⁻¹| ≤ 1 := by
  rw [count_eq_hits N h hd hc]
  have b := hits_bounds N (Nat.chineseRemainder hc h 0).val (d * j) (Nat.mul_pos hd hj)
  rw [Nat.cast_mul, mul_inv_rev] at b
  rw [abs_le]
  constructor <;> linarith [b.1, b.2]

theorem quotient_card_error (N h : ℕ) {d : ℕ} (hd : 0 < d) :
    |((quotientBlock N h d).card : ℝ) - N * (d : ℝ)⁻¹| ≤ 1 := by
  simpa [count] using count_error N h hd (show 0 < 1 by decide) (Nat.coprime_one_right d)

theorem first_moment (N h : ℕ) {d : ℕ} (hd : 0 < d) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, d.Coprime p) :
    |(∑ r ∈ quotientBlock N h d, multiplicity P (d*r-h)) -
      N * (d : ℝ)⁻¹ * mass P| ≤ P.card := by
  unfold multiplicity mass
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [count, sum_const, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := P) (fun p hm => count_error N h hd (hp p hm).pos (hc p hm))

def diagonal (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2)

theorem diagonal_le (P : Finset ℕ) : diagonal P ≤ mass P :=
  sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)

theorem pair_density (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, ∑ q ∈ P, ((p.lcm q : ℕ) : ℝ)⁻¹) = mass P ^ 2 + diagonal P := by
  unfold mass diagonal
  rw [sq, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hpm
  have diag : (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 =
      ∑ q ∈ P, if q = p then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0 := by
    rw [sum_ite_eq' P p (fun _ => (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2), if_pos hpm]
  rw [diag, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hqm
  by_cases he : q = p
  · subst q
    rw [Nat.lcm_self, if_pos rfl]
    ring
  · rw [if_neg he, ((Nat.coprime_primes (hp p hpm) (hp q hqm)).mpr (Ne.symm he)).lcm_eq_mul]
    simp [mul_comm]

theorem second_moment (N h : ℕ) {d : ℕ} (hd : 0 < d) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, d.Coprime p) :
    |(∑ r ∈ quotientBlock N h d, multiplicity P (d*r-h) ^ 2) -
       N * (d : ℝ)⁻¹ * (mass P ^ 2 + diagonal P)| ≤ (P.card : ℝ)^2 := by
  have expand : (∑ r ∈ quotientBlock N h d, multiplicity P (d*r-h) ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, count N h d (p.lcm q) := by
    unfold count multiplicity
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro r _
    by_cases a : p ∣ d*r-h <;> by_cases b : q ∣ d*r-h <;> simp [Nat.lcm_dvd_iff, a, b]
  rw [expand, ← pair_density P hp]
  have pair (p) (hpm : p ∈ P) (q) (hqm : q ∈ P) : d.Coprime (p.lcm q) := by
    by_cases he : p = q
    · subst q
      simpa using hc p hpm
    · rw [((Nat.coprime_primes (hp p hpm) (hp q hqm)).mpr he).lcm_eq_mul]
      exact (hc p hpm).mul_right (hc q hqm)
  simp only [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ P, ∑ _q ∈ P, (1 : ℝ) := by
      apply sum_le_sum
      intro p hpm
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun q hqm =>
        count_error N h hd (Nat.lcm_pos (hp p hpm).pos (hp q hqm).pos) (pair p hpm q hqm)
    _ = _ := by simp [sq]

def variance (N h d : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ r ∈ quotientBlock N h d, (multiplicity P (d*r-h) - mass P)^2

/-- Paper 11 (2). This counts repeated prime powers once on the diagonal. -/
theorem variance_error (N h : ℕ) {d : ℕ} (hd : 0 < d) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, d.Coprime p) :
    |variance N h d P - N * (d : ℝ)⁻¹ * diagonal P| ≤ ((P.card : ℝ) + mass P)^2 := by
  have h0 := abs_le.mp (quotient_card_error N h hd)
  have h1 := abs_le.mp (first_moment N h hd P hp hc)
  have h2 := abs_le.mp (second_moment N h hd P hp hc)
  have a := mul_le_mul_of_nonneg_right h0.1 (sq_nonneg (mass P))
  have b := mul_le_mul_of_nonneg_right h0.2 (sq_nonneg (mass P))
  have c := mul_le_mul_of_nonneg_right h1.1 (mass_nonneg P)
  have e := mul_le_mul_of_nonneg_right h1.2 (mass_nonneg P)
  simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul]
  rw [abs_le]
  constructor <;> linarith only [a, b, c, e, h2.1, h2.2]

end
end Chowla.Extraction
