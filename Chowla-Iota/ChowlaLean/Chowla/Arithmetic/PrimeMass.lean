import Chowla.Arithmetic.BandMass
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial

/-! Elementary bounds for the reciprocal mass in a single band.
The constants have slack. Legendre's formula for factorials suffices. -/

open Finset
namespace Chowla.Paper11
noncomputable section

def logWeight (n : ℕ) : ℝ :=
  ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log p / p

private theorem factorial_primes (n : ℕ) :
    n.factorial.primeFactors = (Ioc 0 n).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primeFactors, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp.pos, hp.dvd_factorial.mp hd⟩, hp⟩
  · rintro ⟨⟨_, hl⟩, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hl, n.factorial_ne_zero⟩

theorem log_factorial_sum (n : ℕ) :
    Real.log n.factorial =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (n.factorial.factorization p : ℝ) * Real.log p := by
  have eq : (n.factorial : ℝ) =
      ∏ p ∈ (Ioc 0 n).filter Nat.Prime, (p : ℝ) ^ n.factorial.factorization p := by
    rw [← factorial_primes]
    exact_mod_cast Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  rw [eq, Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    have hp' := (mem_filter.mp hp).2.pos
    positivity

private theorem exponent_bounds {n p : ℕ} (hp : p.Prime) (hle : p ≤ n) :
    n ≤ 2 * n.factorial.factorization p * p ∧ n.factorial.factorization p * p ≤ 2 * n := by
  have hlow : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa only [pow_one] using single_le_sum
      (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have hpos : 0 < n / p := Nat.div_pos hle hp.pos
  constructor
  · calc
      n ≤ n / p * p + p := (Nat.lt_div_mul_add hp.pos).le
      _ = (n / p + 1) * p := by ring
      _ ≤ _ := Nat.mul_le_mul_right p (by omega)
  · have h2 := hp.two_le
    have hh := (Nat.le_div_iff_mul_le (show 0 < p - 1 by omega)).mp
      (Nat.factorization_factorial_le_div_pred hp n)
    calc
      _ ≤ n.factorial.factorization p * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (n.factorial.factorization p * (p - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem factorial_logWeight_bounds (n : ℕ) :
    n * logWeight n ≤ 2 * Real.log n.factorial ∧
    Real.log n.factorial ≤ 2 * n * logWeight n := by
  rw [log_factorial_sum]
  unfold logWeight
  simp only [mul_sum]
  constructor
  · apply sum_le_sum
    intro p h
    have hp := (mem_filter.mp h).2
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.pos)
    have hb : (n : ℝ) ≤ 2 * (n.factorial.factorization p : ℝ) * p := by
      exact_mod_cast (exponent_bounds hp (mem_Ioc.mp (mem_filter.mp h).1).2).1
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right hb hl).trans_eq (by ring)
  · apply sum_le_sum
    intro p h
    have hp := (mem_filter.mp h).2
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.pos)
    have hb : (n.factorial.factorization p : ℝ) * p ≤ 2 * n := by
      exact_mod_cast (exponent_bounds hp (mem_Ioc.mp (mem_filter.mp h).1).2).2
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    exact le_trans (le_of_eq (by ring : (n.factorial.factorization p : ℝ) * Real.log p * p =
      n.factorial.factorization p * p * Real.log p)) (mul_le_mul_of_nonneg_right hb hl)

theorem logWeight_upper {n : ℕ} (hn : 0 < n) :
    logWeight n ≤ 2 * Real.log n := by
  have hp : (0 : ℝ) < n := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.log_le_log hf
    (show (n.factorial : ℝ) ≤ (n : ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [Real.log_pow] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h, (factorial_logWeight_bounds n).1]

private theorem factorial_tail (n m : ℕ) (h : m ≤ n) :
    ((n : ℝ) - m) * Real.log ((m : ℝ) + 1) ≤ Real.log n.factorial := by
  have hn : (m + 1) ^ (n - m) ≤ n.factorial := by
    have b := Nat.factorial_mul_pow_le_factorial (m := m) (n := n - m)
    rw [Nat.add_sub_of_le h] at b
    exact le_trans (Nat.le_mul_of_pos_left _ m.factorial_pos) b
  have hcast : ((m : ℝ) + 1) ^ (n - m) ≤ n.factorial := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow, Nat.cast_sub h] at hlog
  exact hlog

theorem logWeight_lower (w : ℝ) (hw : 8 ≤ w) :
    21 / 8 * w ≤ logWeight ⌊Real.exp (8 * w)⌋₊ := by
  let n := ⌊Real.exp (8 * w)⌋₊
  let m := n / 4
  have hm : 4 * m ≤ n := by dsimp [m]; omega
  have hn : 0 < n := by
    apply Nat.floor_pos.mpr
    exact Real.one_le_exp (by linarith)
  have h1 : Real.exp (7 * w) ≤ (m : ℝ) + 1 := by
    have h2 := Real.add_one_le_exp w
    have h3 : (n : ℝ) + 1 ≤ 4 * ((m : ℝ) + 1) := by
      exact_mod_cast (show n + 1 ≤ 4 * (m + 1) by dsimp [m]; omega)
    have h4 : Real.exp (8 * w) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h5 := mul_le_mul_of_nonneg_left (show 4 ≤ Real.exp w by linarith)
      (Real.exp_pos (7 * w)).le
    rw [← Real.exp_add, show 7 * w + w = 8 * w by ring] at h5
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at hlog
  have hmc : (4 : ℝ) * m ≤ n := by exact_mod_cast hm
  have htail : 3 / 4 * (n : ℝ) * (7 * w) ≤ 2 * n * logWeight n := by
    calc
      _ ≤ ((n : ℝ) - m) * Real.log ((m : ℝ) + 1) :=
        mul_le_mul (by linarith) hlog (by linarith) (by linarith)
      _ ≤ _ := (factorial_tail n m (by omega)).trans (factorial_logWeight_bounds n).2
  change 21 / 8 * w ≤ logWeight n
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n)
  linarith only [htail]

def primeWindow (w : ℝ) : Finset ℕ :=
  (Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (8*w)⌋₊).filter Nat.Prime

theorem logWeight_window {w : ℝ} (hw : 8 ≤ w) :
    (∑ p ∈ primeWindow w, Real.log p / p) =
      logWeight ⌊Real.exp (8 * w)⌋₊ - logWeight ⌊Real.exp (w)⌋₊ := by
  have hle : ⌊Real.exp (w)⌋₊ ≤ ⌊Real.exp (8 * w)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  unfold primeWindow logWeight
  simp only [sum_filter]
  exact eq_sub_of_add_eq' (sum_Ioc_consecutive _ (Nat.zero_le _) hle)

theorem window_mass_bounds {w : ℝ} (hw : 8 ≤ w) :
    1 / 16 ≤ (∑ p ∈ primeWindow w, (p : ℝ)⁻¹) ∧ (∑ p ∈ primeWindow w, (p : ℝ)⁻¹) ≤ 16 := by
  have hpos : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) hw
  have hprefix (t : ℝ) (ht : 0 < t) :
      logWeight ⌊Real.exp t⌋₊ ≤ 2 * t := by
    have hx : 0 < ⌊Real.exp t⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp ht.le)
    have he := Real.log_le_log (by positivity : (0 : ℝ) < ⌊Real.exp t⌋₊)
      (Nat.floor_le (Real.exp_pos t).le)
    rw [Real.log_exp] at he
    exact (logWeight_upper hx).trans (by linarith)
  have hl : 0 ≤ logWeight ⌊Real.exp w⌋₊ := by
    apply sum_nonneg
    intro p hp
    have hp0 := (mem_filter.mp hp).2.pos
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp0)) (by positivity)
  have lo := logWeight_lower w hw
  have hi := hprefix w hpos
  have hi' := hprefix (8 * w) (by positivity)
  have hs : ∀ p ∈ primeWindow w, w ≤ Real.log p ∧ Real.log p ≤ 8 * w := by
    intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (show (Real.exp w < p ∧ (p : ℝ) ≤ Real.exp (8*w)) ∧ p.Prime by
      simpa only [primeWindow, mem_filter, mem_Ioc, Nat.floor_lt (Real.exp_pos _).le,
        Nat.le_floor_iff (Real.exp_pos _).le] using hp)
    have he := Real.log_le_log (Real.exp_pos _) h₁.le
    have he' := Real.log_le_log (lt_trans (Real.exp_pos _) h₁) h₂
    rw [Real.log_exp] at he he'
    exact ⟨he, he'⟩
  have weightLo : w * (∑ p ∈ primeWindow w, (p : ℝ)⁻¹) ≤ ∑ p ∈ primeWindow w, Real.log p / p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hs p hp).1 (by positivity)
  have weightHi : (∑ p ∈ primeWindow w, Real.log p / p) ≤ 8 * w * (∑ p ∈ primeWindow w, (p : ℝ)⁻¹) := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hs p hp).2 (by positivity)
  rw [logWeight_window hw] at weightLo weightHi
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [weightHi, lo, hi, hpos]
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [weightLo, hi', hl]

theorem logWeight_interval (N i : ℕ) (hw : 8 ≤ width N i) :
    (∑ p ∈ band N i, Real.log p / p) =
      logWeight ⌊Real.exp (8 * width N i)⌋₊ - logWeight ⌊Real.exp (width N i)⌋₊ := by
  exact logWeight_window hw

theorem band_mass_bounds {N i : ℕ} (hw : 8 ≤ width N i) :
    1 / 16 ≤ bandMass N i ∧ bandMass N i ≤ 16 :=
  window_mass_bounds hw

end
end Chowla.Paper11
