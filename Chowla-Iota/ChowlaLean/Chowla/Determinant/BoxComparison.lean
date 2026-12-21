import Chowla.Determinant.SharedFactors
import Chowla.Analysis.MinorArcs

/-! Group each rectangular coefficient by the integer product. This
retains its signed multiplicity and separates the two divisor variables.
Paper 11 (7) follows from the exact coprime joint-cofactor identity. -/

open Finset
namespace Chowla.Paper11
open Extraction Analysis
noncomputable section

abbrev Kernel := ℕ → ℕ → ℕ → ℕ → ℝ

def jointKernel (N h : ℕ) : Kernel := fun d e n m =>
  joint (2*N+h) d e (n+h) (m+h)

def deltaKernel (h : ℕ) (C : Kernel) : Kernel := fun d e n m =>
  (if e*(n+h) = d*(m+h) then 1 else 0) - C d e n m

def pair (N : ℕ) (w : ℕ → ℝ) (C : Kernel) (d e : ℕ) : ℝ :=
  ∑ n ∈ block N, ∑ m ∈ block N, w n * w m * C d e n m

def major (N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (C : Kernel) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, pair N w C d e

def minor (N h : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (C : Kernel) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, if d.Coprime e then pair N w (deltaKernel h C) d e else 0

def correction (N h : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (C : Kernel) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D with ¬ d.Coprime e, (pair N w (jointKernel N h) d e - pair N w C d e)

def sample (N h : ℕ) (w : ℕ → ℝ) (d r : ℕ) : ℝ :=
  ∑ n ∈ block N, w n * if n+h = d*r then (1 : ℝ) else 0

theorem sample_eq (N h : ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    sample N h w d r = if r ∈ quotientBlock N h d then w (d*r-h) else 0 := by
  unfold sample
  simp only [mem_quotientBlock hd]
  split
  · next hr =>
    rw [sum_eq_single_of_mem (d*r-h) (show d*r-h ∈ block N from mem_Ioc.mpr (by omega))]
    · simp [Nat.sub_add_cancel (show h ≤ d*r by omega)]
    intro n _ hne
    simp [show n+h ≠ d*r by omega]
  · next hr =>
    apply sum_eq_zero
    intro n hn
    obtain ⟨a,b⟩ := mem_Ioc.mp hn
    simp [show n+h ≠ d*r by omega]

theorem joint_pair (N h : ℕ) (w : ℕ → ℝ) (d e : ℕ) :
    pair N w (jointKernel N h) d e =
    ∑ r ∈ Ioc 0 (2*N+h), sample N h w d r * sample N h w e r := by
  unfold pair jointKernel joint sample
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := Ioc _ _)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := Ioc _ _)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro r _
  ring

theorem coeff_bound {N n : ℕ} (j : ℕ) (c : ℝ) (b : ℕ) (hn : 2 ≤ N) (hm : n ∈ block N) :
    |kept N c (slice (primes N j) c b) n| ≤ factorBound j := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ slice (primes N j) c b, if p ∣ n then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p _
      unfold atom
      split
      · next ht => rw [if_pos ht.1]; exact abs_liouville_le _
      · rw [abs_zero]; split <;> norm_num
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      apply le_trans _ (factor_count j hn (by omega : 0 < n) h2)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))

theorem box_joint {N h a b : ℕ} {D P : Finset ℕ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ d ∈ D, 0 < d) (hp : ∀ p ∈ P, 0 < p) :
    boxEnergy N h c D P a b =
      major N (slice D c a) (kept N c (slice P c b)) (jointKernel N h) := by
  let w := kept N c (slice P c b)
  have hs (r : ℕ) : boxRow N h c D P a b r = ∑ d ∈ slice D c a, sample N h w d r := by
    apply sum_congr rfl
    intro d hm
    have hpos := hd d (mem_filter.mp hm).1
    rw [sample_eq N h w hpos]
    split
    · rfl
    · next hu =>
      apply sum_eq_zero
      intro p hpm
      exact by_contra fun ha => hu (atom_support hc hpos (hp p (mem_filter.mp hpm).1) ha)
  unfold boxEnergy major
  simp only [hs, sq, sum_mul_sum, joint_pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]

theorem comparison (N h : ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d)
    (w : ℕ → ℝ) (C : Kernel) :
    major N D w (jointKernel N h) =
      major N D w C + minor N h D w C + correction N h D w C := by
  unfold major minor correction
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hm
  apply sum_congr rfl
  intro e _
  by_cases hh : d.Coprime e
  · rw [if_pos hh, if_neg (not_not.mpr hh), add_zero]
    unfold pair jointKernel deltaKernel
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
    apply sum_congr rfl
    intro m _
    rw [joint_coprime (hd d hm) (by omega) (by omega) hh]
    ring
  · rw [if_neg hh, if_pos hh]
    ring

end
end Chowla.Paper11
