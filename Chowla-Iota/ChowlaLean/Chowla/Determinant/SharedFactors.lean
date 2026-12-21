import Chowla.Analysis.BoxTest

/-! Common factors in the divisor slice of Paper 11 §3. -/

open Finset Filter
namespace Chowla.Paper11
noncomputable section

def primeFloor (N : ℕ) : ℝ := Real.exp ((Real.log N) ^ ((1 : ℝ)/12))

theorem primeFloor_pos (N : ℕ) : 0 < primeFloor N := Real.exp_pos _

theorem primeFloor_le {N i p : ℕ} (hl : 1 ≤ Real.log N) (hp : p ∈ band N i) :
    primeFloor N ≤ p := by
  apply le_trans _ (mem_band.mp hp).1.1.le
  apply Real.exp_le_exp.mpr
  exact le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hl) _)
    (one_le_pow₀ (by norm_num))

theorem eventual_primeFloor (A : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, A * (Real.log N)^k ≤ primeFloor N := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp log_cutoff
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (12*k)).comp hg
  have hh := ht.const_mul A
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),
    log_cutoff.eventually (eventually_ge_atTop 0)] with N hn hl
  let x := (Real.log N) ^ ((1 : ℝ)/12)
  have hx : x^12 = Real.log N := by
    unfold x
    rw [← Real.rpow_mul_natCast hl, show (1 : ℝ) / 12 * ↑(12:ℕ) = 1 by norm_num, Real.rpow_one]
  change A * (x^(12*k) * Real.exp (-x)) < 1 at hn
  rw [pow_mul, hx, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _), one_mul] at hn
  exact hn.le

theorem slice_bounds {D : Finset ℕ} {a d : ℕ} {c : ℝ} (hc : 0 < c) (he : Real.exp c < 2)
    (hd : ∀ d ∈ D, 0 < d) (hm : d ∈ slice D c a) :
    scale c a ≤ d ∧ (d : ℝ) ≤ 2 * scale c a := by
  obtain ⟨h,hb⟩ := mem_filter.mp hm
  have hh := bin_bounds hc (hd d h)
  rw [hb, scale_succ] at hh
  exact ⟨hh.1, hh.2.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right he.le (scale_pos _ _).le)⟩

theorem multiple_count {P : Finset ℕ} {p : ℕ} {Y f : ℝ}
    (hy : 0 < Y) (hf : 0 < f) (hp : f ≤ p)
    (hu : ∀ e ∈ P, 0 < e ∧ (e : ℝ) ≤ 2*Y) :
    ((P.filter (p ∣ ·)).card : ℝ) ≤ 2*Y/f := by
  let S := P.filter (p ∣ ·)
  let g := fun e : ℕ => e / p
  have hi : Set.InjOn g ↑S := by
    intro e he b hb h
    exact (Nat.div_left_inj (mem_filter.mp he).2 (mem_filter.mp hb).2).mp h
  change (S.card : ℝ) ≤ _
  rw [← card_image_of_injOn hi]
  apply small_card (by positivity)
  intro k hk
  obtain ⟨e,he,rfl⟩ := mem_image.mp hk
  obtain ⟨hm,hdiv⟩ := mem_filter.mp he
  have hpos := (hu e hm).1
  have eq : g e * p = e := Nat.div_mul_cancel hdiv
  constructor
  · exact Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at eq; omega
  rw [le_div_iff₀ hf]
  apply (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (g e))).trans
  rw [← Nat.cast_mul, eq]
  exact (hu e hm).2

theorem shared_count {N d : ℕ} {T : Choice} {S : Finset ℕ} {Y : ℝ}
    (hl : 1 ≤ Real.log N) (hy : 0 < Y) (hd : d ∈ products N T)
    (hu : ∀ e ∈ S, 0 < e ∧ (e : ℝ) ≤ 2*Y) :
    ((S.filter (fun e => ¬ d.Coprime e)).card : ℝ) ≤ T.card * (2*Y/primeFloor N) := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hd
  let p := fun i : ↥T => g i.val i.property
  let A := fun i : ↥T => S.filter (p i ∣ ·)
  have hi (i : ↥T) : p i ∈ band N i.val := mem_pi.mp hg i.val i.property
  have hs : S.filter (fun e => ¬ (∏ i ∈ T.attach, p i).Coprime e) ⊆ T.attach.biUnion A := by
    intro e he
    obtain ⟨hm,h⟩ := mem_filter.mp he
    rw [Nat.coprime_prod_left_iff] at h
    push Not at h
    obtain ⟨i,hi',hn⟩ := h
    exact mem_biUnion.mpr ⟨i,hi',mem_filter.mpr
      ⟨hm, by_contra fun hdiv => hn ((mem_band.mp (hi i)).2.coprime_iff_not_dvd.mpr hdiv)⟩⟩
  have hle := (card_le_card hs).trans (card_biUnion_le (t := A))
  apply (Nat.cast_le.mpr hle : (_ : ℝ) ≤ _).trans
  rw [Nat.cast_sum, ← card_attach (s := T), ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ =>
    multiple_count hy (primeFloor_pos _) (primeFloor_le hl (hi i)) hu

end
end Chowla.Paper11
