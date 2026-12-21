import Chowla.Determinant.Comparison
import Chowla.Foundations.DiscreteIota

/-! Exact finite decomposition in Paper 11 (7). The function C is an
arbitrary real comparison kernel. Its bounds must be proved separately. -/

open Finset
namespace Chowla.Analysis
noncomputable section
variable {ι : Type}

/-- Typically d i is the divisor, x i is the product mn plus H. -/
def joint (U a b x y : ℕ) : ℝ :=
  ∑ r ∈ Ioc 0 U, (if x = a * r then (1 : ℝ) else 0) *
    (if y = b * r then (1 : ℝ) else 0)

theorem joint_coprime {U a b x y : ℕ} (ha : 0 < a) (hx : 0 < x) (hu : x ≤ U)
    (hab : a.Coprime b) :
    joint U a b x y = if b * x = a * y then 1 else 0 := by
  unfold joint
  by_cases h : b * x = a * y
  · rw [if_pos h]
    obtain ⟨r, hr, hs⟩ := (Determinant.common_cofactor_iff ha hab x y).mpr h
    have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hr; omega)
    have hru : r ≤ U := (Nat.le_of_dvd hx (show r ∣ x from ⟨a, hr.trans (Nat.mul_comm _ _)⟩)).trans hu
    rw [sum_eq_single_of_mem r (mem_Ioc.mpr ⟨hr0, hru⟩)]
    · simp [hr, hs]
    · intro k _ hk
      have hne : x ≠ a * k := fun he => hk (Nat.mul_left_cancel ha (he.symm.trans hr))
      simp [hne]
  · rw [if_neg h]
    apply sum_eq_zero
    intro r _
    by_cases h1 : x = a * r
    · have h2 : y ≠ b * r := fun h2 =>
        h ((Determinant.common_cofactor_iff ha hab x y).mp ⟨r, h1, h2⟩)
      simp [h2]
    · simp [h1]

def rowSquare (I : Finset ι) (U : ℕ) (d x : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ r ∈ Ioc 0 U, (∑ i ∈ I, w i * if x i = d i * r then (1 : ℝ) else 0) ^ 2

theorem expand_square (I : Finset ι) (U : ℕ) (d x : ι → ℕ) (w : ι → ℝ) :
    rowSquare I U d x w =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * joint U (d i) (d j) (x i) (x j) := by
  unfold rowSquare joint
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  ring

/-- The comparison is taken on *all* pairs. The shared-factor correction
must therefore subtract the comparison there as well. -/
theorem compare_square (I : Finset ι) (U : ℕ) (d x : ι → ℕ) (w : ι → ℝ)
    (C : ι → ι → ℝ) (hd : ∀ i ∈ I, 0 < d i) (hx : ∀ i ∈ I, x i ∈ Ioc 0 U) :
    rowSquare I U d x w =
      (∑ i ∈ I, ∑ j ∈ I, w i * w j * C i j) +
      (∑ i ∈ I, ∑ j ∈ I, if (d i).Coprime (d j) then
        w i * w j * ((if d j * x i = d i * x j then 1 else 0) - C i j) else 0) +
      (∑ i ∈ I, ∑ j ∈ I, if (d i).Coprime (d j) then 0 else
        w i * w j * (joint U (d i) (d j) (x i) (x j) - C i j)) := by
  rw [expand_square]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  obtain ⟨hpos, hub⟩ := mem_Ioc.mp (hx i hi)
  by_cases h : (d i).Coprime (d j)
  · rw [if_pos h, if_pos h, joint_coprime (hd i hi) hpos hub h]
    ring
  · rw [if_neg h, if_neg h]
    ring

end
end Chowla.Analysis
