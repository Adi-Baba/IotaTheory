import Chowla.Arithmetic.ExtractionRange

/-! A uniform L¹ bound on the extraction error in Paper 11 §2. -/

open Finset Filter
namespace Chowla.Extraction
noncomputable section

structure Bounds (N : ℕ) (D P : Finset ℕ) (B : ℝ) : Prop where
  positive : ∀ d ∈ D, 0 < d
  prime : ∀ p ∈ P, p.Prime
  coprime : ∀ d ∈ D, ∀ p ∈ P, Nat.Coprime d p
  density : mass D ≤ B
  small : (D.card : ℝ) ≤ N
  error : (D.card : ℝ) * ((P.card : ℝ) + mass P)^2 ≤ 4 * N

theorem mass_le_card {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    mass P ≤ P.card := by
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) :=
      sum_le_sum fun p h => inv_le_one_of_one_le₀ (by exact_mod_cast (hp p h).one_le)
    _ = _ := by simp

theorem bounds_of_size {N : ℕ} {D P : Finset ℕ} {E B : ℝ}
    (hd : ∀ d ∈ D, 0 < d) (hp : ∀ p ∈ P, p.Prime)
    (hc : ∀ d ∈ D, ∀ p ∈ P, Nat.Coprime d p) (hb : mass D ≤ B)
    (he : 1 ≤ E) (hn : E^4 = N) (hD : (D.card : ℝ) ≤ E) (hP : (P.card : ℝ) ≤ E) :
    Bounds N D P B := by
  have h0 : 0 ≤ E := by linarith
  refine ⟨hd, hp, hc, hb, hD.trans ?_, ?_⟩
  · rw [← hn]
    simpa using pow_le_pow_right₀ he (show 1 ≤ 4 by decide)
  · have hm := mass_nonneg P
    calc
      _ ≤ E * (E + E)^2 := by gcongr; exact (mass_le_card hp).trans hP
      _ = 4 * E^3 := by ring
      _ ≤ 4 * E^4 := by gcongr; norm_num
      _ = _ := by rw [hn]

variable {N : ℕ} {D P : Finset ℕ} {B : ℝ}

theorem Bounds.pairs (b : Bounds N D P B) (h : ℕ) :
    ((D.sigma (fun d => quotientBlock N h d)).card : ℝ) ≤ (B + 4) * N := by
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ D, ((N : ℝ) * (d : ℝ)⁻¹ + 1) := by
      apply sum_le_sum
      intro d hd
      linarith only [(abs_le.mp (quotient_card_error N h (b.positive d hd))).2]
    _ = N * mass D + (D.card : ℝ) := by simp [mass, sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left b.density (Nat.cast_nonneg N : (0:ℝ) ≤ N),
      b.small, Nat.cast_nonneg (α := ℝ) N]

theorem Bounds.variance_sum (b : Bounds N D P B) (h : ℕ) (hs : 1 ≤ mass P) :
    (∑ d ∈ D, variance N h d P) ≤ (B + 4) * N * mass P := by
  calc
    _ ≤ ∑ d ∈ D, ((N : ℝ) * (d : ℝ)⁻¹ * mass P + ((P.card : ℝ) + mass P)^2) := by
      apply sum_le_sum
      intro d hd
      have hv := (abs_le.mp (variance_error N h (b.positive d hd) P b.prime
        (b.coprime d hd))).2
      linarith only [hv, mul_le_mul_of_nonneg_left (diagonal_le P)
        (by positivity : 0 ≤ (N : ℝ) * (d : ℝ)⁻¹)]
    _ = N * mass D * mass P + (D.card : ℝ) * ((P.card : ℝ) + mass P)^2 := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      have hn : 0 ≤ (N : ℝ) := by positivity
      linarith only [mul_le_mul_of_nonneg_right b.density (mul_nonneg hn (mass_nonneg P)),
        b.error, mul_le_mul_of_nonneg_left hs hn]

def deviation (N h : ℕ) (D P : Finset ℕ) : ℝ :=
  ∑ d ∈ D, ∑ r ∈ quotientBlock N h d, |multiplicity P (d*r-h) - mass P|

theorem Bounds.deviation_sq (b : Bounds N D P B) (h : ℕ) (hs : 1 ≤ mass P) :
    deviation N h D P ^ 2 ≤ ((B+4)*N)^2 * mass P := by
  let s := D.sigma (fun d => quotientBlock N h d)
  have hh := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun z => |multiplicity P (z.1*z.2-h) - mass P|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hh
  unfold deviation
  rw [sum_sigma' D (fun d => quotientBlock N h d)]
  apply hh.trans
  rw [show ((B+4)*N)^2 * mass P = ((B+4)*N) * ((B+4)*N * mass P) by ring]
  have hn := b.pairs h
  apply mul_le_mul hn _ (sum_nonneg fun _ _ => sq_nonneg _)
    ((Nat.cast_nonneg _).trans hn)
  rw [sum_sigma]
  exact b.variance_sum h hs

theorem Bounds.deviation_le (b : Bounds N D P B) (h : ℕ) (hs : 1 ≤ mass P)
    {t : ℝ} (ht : 0 < t) (hl : (B+4)^2 ≤ t^2 * mass P) :
    deviation N h D P ≤ t * N * mass P := by
  have hp := mass_nonneg P
  apply le_of_sq_le_sq _ (by positivity)
  apply (b.deviation_sq h hs).trans
  linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (N : ℝ)^2 * mass P)]

end
end Chowla.Extraction

namespace Chowla.Paper11
open Extraction
noncomputable section

theorem eventual_bounds (K j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ T ∈ (family K N).choices,
      Bounds N (products N T) (primes N j) (16^K) := by
  filter_upwards [eventual_product_mass K, eventual_separation K j,
    log_cutoff.eventually (eventually_ge_atTop 0), eventually_gt_atTop 0] with N hb hd hn hn'
  intro T ht
  have hu := Real.exp_le_exp.mpr (level_le hn j)
  have he : 1 ≤ Real.exp (level N 0) := Real.one_le_exp (by unfold level; positivity)
  have hp : ∀ p ∈ primes N j, p.Prime := fun _ h => (mem_primes.mp h).2
  refine bounds_of_size (fun _ h => products_pos h) hp ?_ (hb T ht) he ?_ ?_ ?_
  · intro d hdm p hpm
    have hl : (d : ℝ) < p := lt_of_le_of_lt (hd T ht d hdm) (mem_primes.mp hpm).1.1
    exact ((hp p hpm).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (products_pos hdm) (by exact_mod_cast hl))).symm
  · rw [← Real.exp_nat_mul, level, show (↑(4 : ℕ) : ℝ) * (Real.log N / (4 * 8^0)) =
      Real.log N by norm_num; ring, Real.exp_log (by positivity)]
  · exact small_card (Real.exp_pos _).le fun d h => ⟨products_pos h, (hd T ht d h).trans hu⟩
  · exact small_card (Real.exp_pos _).le fun p h => ⟨(hp p h).pos, (mem_primes.mp h).1.2⟩

/-- Choose one fixed extraction range, uniformly for all later N and all T. -/
theorem choose_exponent (K : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ N : ℕ in atTop, 1 ≤ mass (primes N j) ∧
      ∀ T ∈ (family K N).choices, ∀ h : ℕ,
        deviation N h (products N T) (primes N j) ≤ t * N * mass (primes N j) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (16 * (1 + ((16 : ℝ)^K + 4)^2 / t^2))
  have hp : 0 < (j : ℝ) := lt_trans (by positivity) hj
  refine ⟨j, by exact_mod_cast hp, ?_⟩
  filter_upwards [eventual_bounds K j, eventual_prime_mass j] with N hb hn
  have h0 : 0 ≤ ((16 : ℝ)^K + 4)^2 / t^2 := by positivity
  have hs : 1 ≤ mass (primes N j) := by linarith only [hj, hn, h0]
  refine ⟨hs, fun T ht' h => (hb T ht').deviation_le h hs ht ?_⟩
  rw [mul_comm (t^2), ← div_le_iff₀ (by positivity)]
  linarith only [hj, hn]

end
end Chowla.Paper11
