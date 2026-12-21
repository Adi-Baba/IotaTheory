import Chowla.Main.Paper11
import Chowla.Arithmetic.ExtractionMoments

/-! Prime extraction for a sequence of fixed exponents tending to zero.
Each exponent is chosen before the cutoff tends to infinity. -/

open Finset Filter
namespace Chowla.Paper11
open Extraction
noncomputable section

def level (N j : ℕ) : ℝ := Real.log N / (4 * (8 : ℝ)^j)

def primes (N j : ℕ) : Finset ℕ :=
  (Ioc ⌊Real.exp (level N j)⌋₊ ⌊Real.exp (level N 0)⌋₊).filter Nat.Prime

theorem mem_primes {N j p : ℕ} :
    p ∈ primes N j ↔
      (Real.exp (level N j) < p ∧ (p : ℝ) ≤ Real.exp (level N 0)) ∧ p.Prime := by
  rw [primes, mem_filter, mem_Ioc, Nat.floor_lt (Real.exp_pos _).le,
    Nat.le_floor_iff (Real.exp_pos _).le]

theorem level_succ (N j : ℕ) : 8 * level N (j+1) = level N j := by
  unfold level
  rw [pow_succ]
  ring

theorem level_le {N : ℕ} (hn : 0 ≤ Real.log N) (j : ℕ) :
    level N j ≤ level N 0 := by
  unfold level
  apply div_le_div_of_nonneg_left hn (by positivity)
  gcongr <;> norm_num

theorem prime_mass_lower (N j : ℕ) (hn : 0 ≤ Real.log N) (hj : 8 ≤ level N j) :
    (j : ℝ) / 16 ≤ mass (primes N j) := by
  induction j with
  | zero => simpa using mass_nonneg (primes N 0)
  | succ j ih =>
    have hl := level_succ N j
    have h1 := ih (by linarith)
    have h2 := (window_mass_bounds hj).1
    have hs : (∑ p ∈ primeWindow (level N (j+1)), (p : ℝ)⁻¹) +
        mass (primes N j) = mass (primes N (j+1)) := by
      unfold mass primeWindow primes
      rw [hl]
      simp only [sum_filter]
      exact sum_Ioc_consecutive _
        (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
        (Nat.floor_mono (Real.exp_le_exp.mpr (level_le hn j)))
    push_cast
    linarith only [h1, h2, hs]

theorem eventual_prime_mass (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, (j : ℝ) / 16 ≤ mass (primes N j) := by
  have h := log_cutoff.atTop_div_const (by positivity : 0 < 4 * (8 : ℝ)^j)
  filter_upwards [log_cutoff.eventually (eventually_ge_atTop 0),
    h.eventually (eventually_ge_atTop 8)] with N hn hj
  exact prime_mass_lower N j hn hj

theorem eventual_separation (K j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ T ∈ (family K N).choices, ∀ d ∈ products N T,
        (d : ℝ) ≤ Real.exp (level N j) := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp log_cutoff
  filter_upwards [log_cutoff.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (4 * (8 : ℝ)^j * K))] with N hn hk
  intro T ht d hd
  apply (product_cutoff (K := K) hn ⟨T,d⟩ (mem_sigma.mpr ⟨ht, hd⟩)).trans
  apply Real.exp_le_exp.mpr
  have hp : 0 < Real.log N := by linarith
  have h := mul_le_mul_of_nonneg_right hk
    (Real.rpow_pos_of_pos hp ((1 : ℝ) / 4)).le
  change _ * (Real.log N) ^ ((1 : ℝ) / 4) ≤
    (Real.log N) ^ ((3 : ℝ) / 4) * (Real.log N) ^ ((1 : ℝ) / 4) at h
  rw [← Real.rpow_add hp, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at h
  rw [level, le_div_iff₀ (by positivity)]
  linarith only [h]

theorem small_card {D : Finset ℕ} {E : ℝ} (he : 0 ≤ E)
    (hd : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ E) : (D.card : ℝ) ≤ E := by
  have hs : D ⊆ Ioc 0 ⌊E⌋₊ := fun d h => mem_Ioc.mpr
    ⟨(hd d h).1, (Nat.le_floor_iff he).mpr (hd d h).2⟩
  have b := card_le_card hs
  rw [Nat.card_Ioc, Nat.sub_zero] at b
  exact (Nat.le_floor_iff he).mp b

theorem eventual_product_mass (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ T ∈ (family K N).choices,
      mass (products N T) ≤ 16 ^ K := by
  filter_upwards [log_cutoff.eventually (eventually_ge_atTop 1),
    eventual_band_bounds] with N hn hb
  intro T ht
  have hc : T.card = K := (mem_powersetCard.mp ht).2
  rw [mass, product_mass hn, ← hc, ← prod_const]
  exact prod_le_prod (fun i _ => le_trans (by norm_num) (hb i).1) (fun i _ => (hb i).2)

end
end Chowla.Paper11
