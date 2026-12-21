import Chowla.Main.Extracted

/-! Rectangles for Paper 11 §2. We fix a logarithmic mesh c first.
The full complementary interval in each prime bin fits in the original
product range. The two uncovered strips shrink as c decreases. -/

open Finset Filter
namespace Chowla.Paper11
open Extraction
noncomputable section

def bin (c : ℝ) (p : ℕ) : ℕ := ⌊Real.log p / c⌋₊

def scale (c : ℝ) (a : ℕ) : ℝ := Real.exp (a * c)

theorem scale_pos (c : ℝ) (a : ℕ) : 0 < scale c a := Real.exp_pos _

theorem scale_succ (c : ℝ) (a : ℕ) :
    scale c (a+1) = scale c a * Real.exp c := by
  simp [scale, add_mul, Real.exp_add]

theorem bin_bounds {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 0 < p) :
    scale c (bin c p) ≤ p ∧ (p : ℝ) < scale c (bin c p + 1) := by
  have h : 0 ≤ Real.log p / c := div_nonneg
    (Real.log_nonneg (by exact_mod_cast hp)) hc.le
  have hp' : 0 < (p : ℝ) := by positivity
  rw [scale, scale, ← Real.le_log_iff_exp_le hp', ← Real.log_lt_iff_lt_exp hp',
    ← le_div_iff₀ hc, ← div_lt_iff₀ hc, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.floor_le h, Nat.lt_floor_add_one _⟩

def fits (N : ℕ) (c : ℝ) (b m : ℕ) : Prop :=
  (N : ℝ) < scale c b * m ∧ scale c (b+1) * m ≤ 2 * N

instance (N : ℕ) (c : ℝ) (b m : ℕ) : Decidable (fits N c b m) := by
  unfold fits
  infer_instance

def atom (N : ℕ) (c : ℝ) (p n : ℕ) : ℝ :=
  if p ∣ n ∧ fits N c (bin c p) (n / p) then liouville (n / p) else 0

def kept (N : ℕ) (c : ℝ) (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, atom N c p n

theorem fits_support {N p m : ℕ} {c : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hf : fits N c (bin c p) m) : N < p*m ∧ p*m ≤ 2*N := by
  have hb := bin_bounds hc hp
  have h1 := hf.1.trans_le (mul_le_mul_of_nonneg_right hb.1 (Nat.cast_nonneg m))
  have h2 := (mul_le_mul_of_nonneg_right hb.2.le (Nat.cast_nonneg m)).trans hf.2
  exact_mod_cast And.intro h1 h2

/-- Every prime representation of an interior point survives. -/
theorem fits_interior {N p n : ℕ} {c : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hd : p ∣ n) (hl : N * Real.exp c < n) (hu : (n : ℝ) * Real.exp c ≤ 2 * N) :
    fits N c (bin c p) (n / p) := by
  let m := n / p
  have he : (p : ℝ) * m = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have hb := bin_bounds hc hp
  rw [scale_succ] at hb
  unfold fits
  rw [scale_succ]
  constructor
  · apply lt_of_mul_lt_mul_right _ (Real.exp_pos c).le
    apply hl.trans_le
    rw [← he, mul_right_comm (scale _ _)]
    exact mul_le_mul_of_nonneg_right hb.2.le (by positivity)
  · calc
      _ = scale c (bin c p) * m * Real.exp c := by rw [mul_right_comm]
      _ ≤ (p : ℝ) * m * Real.exp c := by gcongr; exact hb.1
      _ ≤ _ := by rw [he]; exact hu

def factorBound (j : ℕ) : ℝ := 2 * (4 * (8 : ℝ)^j)

theorem factorBound_pos (j : ℕ) : 0 < factorBound j := by unfold factorBound; positivity

/-- At most 2/ε different extracted primes can divide one product up to 2N. -/
theorem factor_count {N n : ℕ} (j : ℕ) (hn : 2 ≤ N) (hn' : 0 < n) (hu : n ≤ 2*N) :
    (((primes N j).filter (· ∣ n)).card : ℝ) ≤ factorBound j := by
  let Q := (primes N j).filter (· ∣ n)
  have hq : Q ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primes.mp hp1).2, hp2, hn'.ne'⟩
  have hprod := Nat.le_of_dvd hn' ((prod_dvd_prod_of_subset Q n.primeFactors id hq).trans
    (Nat.prod_primeFactors_dvd n))
  have hle : Real.exp ((Q.card : ℝ) * level N j) ≤ (N : ℝ)^2 := by
    rw [Real.exp_nat_mul, ← prod_const]
    calc
      _ ≤ ∏ p ∈ Q, (p : ℝ) := by
        exact prod_le_prod (fun _ _ => (Real.exp_pos _).le)
          fun _ hp => (mem_primes.mp (mem_filter.mp hp).1).1.1.le
      _ ≤ _ := by
        rw [← Nat.cast_prod]
        exact_mod_cast hprod.trans (hu.trans (by rw [sq]; exact Nat.mul_le_mul_right N hn))
  have hl := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp, Real.log_pow, level, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hl
  have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  change (Q.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ hp
  unfold factorBound
  push_cast at hl
  linarith only [hl]

theorem kept_diff_le {N n : ℕ} (j : ℕ) {c : ℝ} (hc : 0 < c)
    (hn : 2 ≤ N) (hnl : N < n) (hnu : n ≤ 2*N) :
    |extracted (primes N j) n - kept N c (primes N j) n| ≤
      (if (n : ℝ) ≤ N * Real.exp c then factorBound j else 0) +
      (if 2 * (N : ℝ) < n * Real.exp c then factorBound j else 0) := by
  unfold extracted kept
  rw [← sum_sub_distrib]
  have hp := factorBound_pos j
  have hle := factor_count j hn (by omega : 0 < n) hnu
  have hu : (∑ p ∈ primes N j, if p ∣ n then (1 : ℝ) else 0) ≤ factorBound j := by
    rw [← sum_filter]
    simpa using hle
  by_cases inside : N * Real.exp c < n ∧ (n : ℝ) * Real.exp c ≤ 2 * N
  · rw [sum_eq_zero, abs_zero]
    · split_ifs <;> positivity
    intro p h
    by_cases hd : p ∣ n
    · simp [atom, hd, fits_interior hc (mem_primes.mp h).2.pos hd inside.1 inside.2]
    · simp [atom, hd]
  · apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (hu.trans ?_)
    · apply sum_le_sum
      intro p _
      by_cases hd : p ∣ n
      · simp only [atom, hd, true_and, if_true]
        split
        · simp
        · simpa using abs_liouville_le (n / p)
      · simp [atom, hd]
    · split_ifs <;> first | linarith | exact False.elim (inside ⟨by linarith, by linarith⟩)

end
end Chowla.Paper11
