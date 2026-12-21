import Chowla.Analysis.ArcKernel

/-! Shift reduction for Paper 11 (6). The scaled error kernel is independent
of h. Both signs of the integer determinant and zero are allowed. -/

open Finset
namespace Chowla.Paper11
noncomputable section

theorem arc_even (R u k : ℝ) : arc R u (-k) = arc R u k := by
  simp [arc, mul_neg, Real.cos_neg]

theorem arcSum_even (Q R k : ℝ) : arcSum Q R (-k) = arcSum Q R k := by
  simp only [arcSum, arc_even]

theorem det_swap (d e n m : ℕ) : det e d m n = -det d e n m := by
  simp [det]

theorem arcKernel_swap (N h d e n m : ℕ) (Y : ℝ) :
    arcKernel h N Y e d m n = arcKernel h N Y d e n m := by
  simp only [arcKernel, det_swap d e n m, dvd_neg, Int.cast_neg, neg_neg]
  have eq (t : ℝ) : t / h + e - d = -(-t / h + d - e) := by ring
  rw [eq, arcSum_even]
  simp only [neg_div, cutoff.neg]

theorem delta_swap (N h d e n m : ℕ) (Y : ℝ) :
    deltaKernel h (arcKernel h N Y) e d m n = deltaKernel h (arcKernel h N Y) d e n m := by
  simp only [deltaKernel, arcKernel_swap N h d e n m Y, show d*(m+h) = e*(n+h) ↔ e*(n+h) = d*(m+h) from eq_comm]

theorem det_match (h d e n m : ℕ) :
    e*(n+h) = d*(m+h) ↔ det d e n m = h*((d : ℤ)-e) := by
  rw [← Nat.cast_inj (R := ℤ)]
  push_cast
  unfold det
  constructor <;> intro he <;> linarith only [he]

theorem delta_off_lattice {h d e n m : ℕ} (N : ℕ) (Y : ℝ)
    (ho : ¬ (h : ℤ) ∣ det d e n m) :
    deltaKernel h (arcKernel h N Y) d e n m = 0 := by
  have hn : e*(n+h) ≠ d*(m+h) := fun hm =>
    ho ⟨(d : ℤ)-e, (det_match h d e n m).mp hm⟩
  simp [deltaKernel, hn, arcKernel, ho]

def scaledDelta (N : ℕ) (Y : ℝ) (d e : ℕ) (j : ℤ) : ℝ :=
  let Q := (Real.log N)^36
  (if j = (e : ℤ)-d then 1 else 0) -
    cutoff ((j : ℝ)/Y) * arcSum Q (2*Q/Y) ((j : ℝ)+d-e)

theorem delta_scaled {h d e n m : ℕ} (N : ℕ) (Y : ℝ) (hh : 0 < h) {j : ℤ}
    (ht : det d e n m = -(h : ℤ)*j) :
    deltaKernel h (arcKernel h N Y) d e n m = scaledDelta N Y d e j := by
  have hp : (h : ℤ) ≠ 0 := by positivity
  have hp' : (h : ℝ) ≠ 0 := by positivity
  have hd : (h : ℤ) ∣ det d e n m := ⟨-j, by rw [ht, neg_mul, mul_neg]⟩
  have he : e*(n+h) = d*(m+h) ↔ j = (e : ℤ)-d := by
    rw [det_match, ht, neg_mul, ← mul_neg, mul_right_inj' hp]
    omega
  simp only [deltaKernel, he, arcKernel, if_pos hd, scaledDelta]
  have hj : -(det d e n m : ℝ)/h = j := by
    rw [ht]
    push_cast
    field_simp
  rw [← div_div, hj]

end
end Chowla.Paper11
