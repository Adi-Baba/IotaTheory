import Chowla.Analysis.BoxBoundary

/-! Exact partition into boxes and the Cauchy–Schwarz bound for one box. -/

open Finset Filter
namespace Chowla.Paper11
open Extraction
noncomputable section

def slice (D : Finset ℕ) (c : ℝ) (a : ℕ) := D.filter fun d => bin c d = a

def bins (N : ℕ) (c : ℝ) := range (bin c N + 1)

def boxRow (N h : ℕ) (c : ℝ) (D P : Finset ℕ) (a b r : ℕ) : ℝ :=
  ∑ d ∈ slice D c a, ∑ p ∈ slice P c b, atom N c p (d*r-h)

def boxEnergy (N h : ℕ) (c : ℝ) (D P : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 (2*N+h), boxRow N h c D P a b r ^ 2

def boxTest (N h : ℕ) (c : ℝ) (D P : Finset ℕ) (a b : ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Ioc 0 (2*N+h), γ r * boxRow N h c D P a b r

theorem atom_support {N h d p r : ℕ} {c : ℝ} (hc : 0 < c) (hd : 0 < d) (hp : 0 < p)
    (ha : atom N c p (d*r-h) ≠ 0) : r ∈ quotientBlock N h d := by
  have hf : p ∣ d*r-h ∧ fits N c (bin c p) ((d*r-h)/p) := by
    by_contra he
    exact ha (if_neg he)
  have hu := fits_support hc hp hf.2
  rw [Nat.mul_div_cancel' hf.1] at hu
  rw [mem_quotientBlock hd]
  omega

theorem kept_by_row (N h : ℕ) {c : ℝ} (hc : 0 < c) {D P : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d) (hp : ∀ p ∈ P, 0 < p) (γ : ℕ → ℝ) :
    keptTest N h c D P γ = ∑ r ∈ Ioc 0 (2*N+h), γ r * ∑ d ∈ D, kept N c P (d*r-h) := by
  simp only [keptTest, mul_sum]
  rw [sum_comm (s := Ioc _ _)]
  apply sum_congr rfl
  intro d hm
  apply sum_subset
  · intro r hr
    obtain ⟨a,b⟩ := mem_Ioc.mp hr
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt a, b.trans (Nat.div_le_self _ _)⟩
  intro r _ hr
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p hpm
  exact by_contra fun ha => hr (atom_support hc (hd d hm) (hp p hpm) ha)

theorem mem_bins {N p : ℕ} {c : ℝ} (hc : 0 < c) (hp : 0 < p) (hu : p ≤ N) :
    bin c p ∈ bins N c := by
  rw [bins, mem_range, Nat.lt_succ_iff]
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (by exact_mod_cast hu)) hc.le)

theorem box_partition (N h : ℕ) {c : ℝ} (hc : 0 < c) {D P : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ N) (hp : ∀ p ∈ P, 0 < p ∧ p ≤ N) (γ : ℕ → ℝ) :
    keptTest N h c D P γ =
      ∑ a ∈ bins N c, ∑ b ∈ bins N c, boxTest N h c D P a b γ := by
  rw [kept_by_row N h hc (fun d m => (hd d m).1) (fun p m => (hp p m).1)]
  have hD := fun d m => mem_bins hc (hd d m).1 (hd d m).2
  have hP := fun p m => mem_bins hc (hp p m).1 (hp p m).2
  unfold boxTest boxRow slice kept
  simp_rw [sum_comm (s := bins N c) (t := Ioc 0 (2*N+h))]
  apply sum_congr rfl
  intro r _
  simp only [← mul_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to hD (fun d => ∑ p ∈ P, atom N c p (d*r-h))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := bins N c)]
  apply sum_congr rfl
  intro d _
  exact (sum_fiberwise_of_maps_to hP _).symm

theorem row_support {N h a b r : ℕ} {c : ℝ} (hc : 0 < c) {D P : Finset ℕ}
    (hd : ∀ d ∈ D, 0 < d) (hp : ∀ p ∈ P, 0 < p)
    (hrow : boxRow N h c D P a b r ≠ 0) : (r : ℝ) * scale c a ≤ 2*N+h := by
  obtain ⟨d,hdm,hd'⟩ := exists_ne_zero_of_sum_ne_zero hrow
  obtain ⟨p,hpm,hp'⟩ := exists_ne_zero_of_sum_ne_zero hd'
  obtain ⟨hdm',ha⟩ := mem_filter.mp hdm
  have hpos := hd d hdm'
  have ht := atom_support hc hpos (hp p (mem_filter.mp hpm).1) hp'
  have hh := ((mem_quotientBlock hpos).mp ht).2
  rw [← ha, mul_comm]
  exact (mul_le_mul_of_nonneg_right (bin_bounds hc hpos).1
    (Nat.cast_nonneg r)).trans (by exact_mod_cast hh)

theorem box_cauchy {N h : ℕ} (hh : h ≤ N) {c : ℝ} (hc : 0 < c)
    {D P : Finset ℕ} (hd : ∀ d ∈ D, 0 < d) (hp : ∀ p ∈ P, 0 < p)
    (a b : ℕ) (γ : ℕ → ℝ) (hg : ∀ r, |γ r| ≤ 1) :
    boxTest N h c D P a b γ ^ 2 ≤ (3*N / scale c a) * boxEnergy N h c D P a b := by
  classical
  let R := Ioc 0 (2*N+h)
  let f := boxRow N h c D P a b
  let g := fun r => if f r ≠ 0 then γ r else 0
  have hs : boxTest N h c D P a b γ = ∑ r ∈ R, g r * f r := by
    apply sum_congr rfl
    intro r _
    change γ r * f r = g r * f r
    by_cases h0 : f r = 0 <;> simp [g, h0]
  rw [hs]
  apply (sum_mul_sq_le_sq_mul_sq R g f).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hy := scale_pos c a
  calc
    _ ≤ ∑ r ∈ R, if f r ≠ 0 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro r _
      by_cases hz : f r = 0
      · simp [g, hz]
      · simp only [g, if_pos hz]
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hg r) 2
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have he : R.filter (fun r => f r ≠ 0) ⊆ Ioc 0 ⌊3*N / scale c a⌋₊ := by
        intro r hr
        obtain ⟨hm, hz⟩ := mem_filter.mp hr
        apply mem_Ioc.mpr
        refine ⟨(mem_Ioc.mp hm).1, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
        rw [le_div_iff₀ hy]
        apply (row_support hc hd hp hz).trans
        linarith [show (h : ℝ) ≤ N by exact_mod_cast hh]
      have hle := card_le_card he
      rw [Nat.card_Ioc, Nat.sub_zero] at hle
      exact (Nat.le_floor_iff (by positivity)).mp hle

end
end Chowla.Paper11
