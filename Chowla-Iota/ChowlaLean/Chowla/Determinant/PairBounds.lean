import Chowla.Determinant.BoxComparison

/-! The two contributions to the error in (7), for one fixed pair.
Here L may absorb the fixed constants in the support of the smooth cutoff. -/

open Finset
namespace Chowla.Paper11
noncomputable section

def KernelControl (N : ℕ) (D : Finset ℕ) (Y L : ℝ) (C : Kernel) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, ∀ n ∈ block N, ∀ m ∈ block N,
    |C d e n m| ≤ L^109 / Y ∧
      (C d e n m ≠ 0 → |(e : ℝ)*n - d*m| ≤ L*Y)

variable {N h d e : ℕ} {Y F L : ℝ} {w : ℕ → ℝ} {C : Kernel} {D : Finset ℕ}

theorem joint_pair_bound (hh : h ≤ N) (hd : 0 < d) (he : 0 < e)
    (hy : 0 < Y) (hdy : Y ≤ d) (hf : 0 ≤ F) (hw : ∀ n ∈ block N, |w n| ≤ F) :
    |pair N w (jointKernel N h) d e| ≤ 3*N/Y * F^2 := by
  have hs (k : ℕ) (hk : 0 < k) (r : ℕ) : |sample N h w k r| ≤ F := by
    rw [sample_eq N h w hk]
    split
    · next hr =>
      obtain ⟨a,b,_⟩ := shifted_bounds hk hr
      exact hw _ (mem_Ioc.mpr ⟨a,b⟩)
    · simpa using hf
  have hu : ((quotientBlock N h d).card : ℝ) ≤ 3*N/Y := by
    rw [quotientBlock, Nat.card_Ioc, le_div_iff₀ hy]
    apply (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) hdy hy.le (by positivity)).trans
    have h1 : ((↑((2*N+h)/d : ℕ) : ℝ) * d) ≤ 2*N+h := by
      exact_mod_cast Nat.div_mul_le_self (2*N+h) d
    exact h1.trans (by linarith [show (h : ℝ) ≤ N by exact_mod_cast hh])
  rw [joint_pair]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Ioc 0 (2*N+h), if r ∈ quotientBlock N h d then F^2 else 0 := by
      apply sum_le_sum
      intro r _
      by_cases hm : r ∈ quotientBlock N h d
      · rw [if_pos hm, abs_mul, sq]
        exact mul_le_mul (hs d hd r) (hs e he r) (abs_nonneg _) hf
      · simp [sample_eq N h w hd, hm]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact le_trans (Nat.cast_le.mpr (card_le_card (fun _ h1 => (mem_filter.mp h1).2))) hu

theorem KernelControl.row_bound (hc : KernelControl N D Y L C)
    (hd : d ∈ D) (he : e ∈ D) (hy : 0 < Y) (hdy : Y ≤ d) (hl : 1 ≤ L)
    {n : ℕ} (hn : n ∈ block N) :
    (∑ m ∈ block N, |C d e n m|) ≤ 3*L^110/Y := by
  classical
  let S := (block N).filter (fun m => C d e n m ≠ 0)
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hd' : 0 < d := by exact_mod_cast hy.trans_le hdy
  have ht (m) (hm : m ∈ S) : |(e : ℝ)*n - d*m| ≤ L*Y :=
    (hc d hd e he n hn m (mem_filter.mp hm).1).2 (mem_filter.mp hm).2
  have hs : (S.card : ℝ) ≤ 3*L := by
    apply le_trans (strip_count (s := S) (W := 2*L*Y) hd' (by positivity) ?_) ?_
    · intro r hr t ht'
      linarith only [(abs_le.mp (ht r hr)).1, (abs_le.mp (ht t ht')).2]
    · rw [← div_eq_mul_inv, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
      have ha : 2*L ≤ 3*L-1 := by linarith
      exact mul_le_mul ha hdy hy.le (by linarith)
  have eq : (∑ m ∈ S, |C d e n m|) = ∑ m ∈ block N, |C d e n m| := by
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have hz : C d e n m = 0 := by_contra fun h => hm' (mem_filter.mpr ⟨hm,h⟩)
    simp [hz]
  rw [← eq]
  calc
    _ ≤ ∑ _m ∈ S, L^109 / Y := sum_le_sum fun m hm =>
      (hc d hd e he n hn m (mem_filter.mp hm).1).1
    _ ≤ 3*L * (L^109 / Y) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

theorem KernelControl.pair_bound (hc : KernelControl N D Y L C)
    (hd : d ∈ D) (he : e ∈ D) (hy : 0 < Y) (hdy : Y ≤ d) (hl : 1 ≤ L)
    (hf : 0 ≤ F) (hw : ∀ n ∈ block N, |w n| ≤ F) :
    |pair N w C d e| ≤ 3*N/Y * F^2 * L^110 := by
  unfold pair
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ block N, F^2 * (3*L^110/Y) := by
      apply sum_le_sum
      intro n hn
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (hc.row_bound hd he hy hdy hl hn) (sq_nonneg F))
      rw [mul_sum]
      apply sum_le_sum
      intro m hm
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hw n hn) (hw m hm) (abs_nonneg _) hf) (abs_nonneg _)
    _ = _ := by rw [sum_const, card_block, nsmul_eq_mul]; ring

/-- The joint count and the comparison on all shared-factor pairs are
both negligible. All constants here are explicit. -/
theorem correction_bound {T : Choice} {c : ℝ} {a : ℕ}
    (hh : h ≤ N) (hl : 1 ≤ Real.log N) (hc : 0 < c) (he : Real.exp c < 2)
    (hf : 0 ≤ F) (hw : ∀ n ∈ block N, |w n| ≤ F)
    (hk : KernelControl N (slice (products N T) c a) (scale c a) (Real.log N) C) :
    |correction N h (slice (products N T) c a) w C| ≤
      24 * T.card * N * scale c a * F^2 * (Real.log N)^110 / primeFloor N := by
  let S := slice (products N T) c a
  let Y := scale c a
  let R := 3*N/Y * F^2 * (Real.log N)^110
  have hy : 0 < Y := scale_pos c a
  have hpf := primeFloor_pos N
  have hlog : 0 < Real.log N := zero_lt_one.trans_le hl
  have hr : 0 ≤ R := by unfold R; positivity
  have hpos (d) (hd : d ∈ S) : 0 < d := products_pos (mem_filter.mp hd).1
  have hslice (d) (hd : d ∈ S) : Y ≤ d ∧ (d : ℝ) ≤ 2 * Y :=
    slice_bounds hc he (fun _ h1 => products_pos h1) hd
  have hu : ∀ d ∈ S, 0 < d ∧ (d : ℝ) ≤ 2*Y :=
    fun d hd => ⟨hpos d hd, (hslice d hd).2⟩
  have hcard := small_card (by positivity : 0 ≤ 2*Y) hu
  have hb (d : ℕ) (hd : d ∈ S) (e : ℕ) (hem : e ∈ S) :
      |pair N w (jointKernel N h) d e - pair N w C d e| ≤ 2*R := by
    have hj := joint_pair_bound hh (hpos d hd) (hpos e hem) hy (hslice d hd).1 hf hw
    have h1 : |pair N w (jointKernel N h) d e| ≤ R :=
      hj.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
    have h2 : |pair N w C d e| ≤ R := hk.pair_bound hd hem hy (hslice d hd).1 hl hf hw
    exact (abs_sub _ _).trans (by linarith only [h1,h2])
  unfold correction
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ S, (T.card : ℝ) * (2*Y/primeFloor N) * (2*R) := by
      apply sum_le_sum
      intro d hd
      apply (abs_sum_le_sum_abs _ _).trans
      have hcnt := shared_count hl hy (T := T) (d := d) (mem_filter.mp hd).1 hu
      apply le_trans _ (mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ 2*R))
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun e hm => hb d hd e (mem_filter.mp hm).1
    _ ≤ 2*Y * (T.card * (2*Y/primeFloor N) * (2*R)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      change _ = 24 * T.card * N * Y * F^2 * (Real.log N)^110 / primeFloor N
      unfold R
      field_simp
      ring

end
end Chowla.Paper11
