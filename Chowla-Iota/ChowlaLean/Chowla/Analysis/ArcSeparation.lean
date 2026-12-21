import Chowla.Analysis.ArcKernel

/-! Separation of the rational arcs in (6), including wraparound at zero.
The translates are indexed by integers, so touching endpoints would count
as overlap. The strict separation holds on every nonempty divisor slice. -/

open Finset Filter
namespace Chowla.Paper11
noncomputable section

def SeparatedArcs (Q R : ℝ) : Prop :=
  ∀ q ∈ Ioc 0 ⌊Q⌋₊, ∀ a ∈ range q, a.Coprime q →
  ∀ s ∈ Ioc 0 ⌊Q⌋₊, ∀ b ∈ range s, b.Coprime s →
  ∀ k l : ℤ, ∀ x : ℝ, |x-((a : ℝ)/q + k)| ≤ R → |x-((b : ℝ)/s + l)| ≤ R →
    q = s ∧ a = b ∧ k = l

private theorem reduced_unique {q a s b : ℕ} {k l : ℤ} (ha : a < q) (hb : b < s)
    (hqa : a.Coprime q) (hsb : b.Coprime s)
    (he : (a : ℝ)/q + k = (b : ℝ)/s + l) : q = s ∧ a = b ∧ k = l := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1 : (a : ℝ)/q < 1 := (div_lt_one hq).mpr (by exact_mod_cast ha)
  have h2 : (b : ℝ)/s < 1 := (div_lt_one hs).mpr (by exact_mod_cast hb)
  have hk : (k : ℝ) < l + (1 : ℝ) := by linarith [show (0:ℝ) ≤ a/(q : ℝ) by positivity]
  have hl : (l : ℝ) < k + (1 : ℝ) := by linarith [show (0:ℝ) ≤ b/(s : ℝ) by positivity]
  have hkl : k = l := by
    have hh : k < l + 1 := by exact_mod_cast hk
    have hh' : l < k + 1 := by exact_mod_cast hl
    omega
  subst l
  have h3 := (div_eq_div_iff hq.ne' hs.ne').mp (add_right_cancel he)
  have heq : a*s = b*q := by exact_mod_cast h3
  have hqs : q ∣ s := hqa.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left q b)
  have hsq : s ∣ q := hsb.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left s a)
  have h := Nat.dvd_antisymm hqs hsq
  subst s
  exact ⟨rfl, Nat.mul_right_cancel (by omega : 0 < q) heq, rfl⟩

theorem separated_of_small {Q R : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (h : 2*R*Q^2 < 1) : SeparatedArcs Q R := by
  intro q hqm a ha hqa s hsm b hb hsb k l x hx hy
  have hq0 := (mem_Ioc.mp hqm).1
  have hs0 := (mem_Ioc.mp hsm).1
  have hq1 := (Nat.le_floor_iff hq).mp (mem_Ioc.mp hqm).2
  have hs1 := (Nat.le_floor_iff hq).mp (mem_Ioc.mp hsm).2
  let u := (a : ℝ)/q + k
  let v := (b : ℝ)/s + l
  let z : ℤ := (a : ℤ)*s - b*q + (k-l)*q*s
  have hdiff : |u-v| ≤ 2*R := by
    unfold u v
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]
  have hz : (z : ℝ) = (u-v)*(q*s) := by
    unfold z u v
    push_cast
    field_simp
    ring
  have hsmall : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)*s)]
    apply lt_of_le_of_lt _ h
    rw [sq]
    exact mul_le_mul hdiff (mul_le_mul hq1 hs1 (by positivity) hq) (by positivity) (by positivity)
  have hzero : z = 0 := by
    by_contra hne
    exact (not_le_of_gt hsmall) (by exact_mod_cast Int.one_le_abs hne)
  rw [hzero, Int.cast_zero, eq_comm, mul_eq_zero] at hz
  exact reduced_unique (mem_range.mp ha) (mem_range.mp hb) hqa hsb
    (sub_eq_zero.mp (hz.resolve_right (by positivity)))

theorem product_lower {N d : ℕ} {T : Choice} (hl : 1 ≤ Real.log N)
    (ht : 0 < T.card) (hd : d ∈ products N T) : primeFloor N ≤ d := by
  have hpos := products_pos hd
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hd
  obtain ⟨i,hi⟩ := card_pos.mp ht
  have hdiv : g i hi ∣ ∏ j ∈ T.attach, g j.val j.property :=
    dvd_prod_of_mem (fun j : ↥T => g j.val j.property) (mem_attach T ⟨i,hi⟩)
  exact (primeFloor_le hl (mem_pi.mp hg i hi)).trans (Nat.cast_le.mpr (Nat.le_of_dvd hpos hdiv))

theorem eventual_arc_separation {c : ℝ} (hc : 0 < c) (he : Real.exp c < 2) :
    ∀ᶠ N : ℕ in atTop, ∀ T ∈ (selected N).choices, ∀ a : ℕ,
      (slice (products N T) c a).Nonempty →
      SeparatedArcs ((Real.log N)^36) (2*(Real.log N)^36/scale c a) := by
  filter_upwards [eventual_primeFloor 10 108,
    log_cutoff.eventually (eventually_ge_atTop 1)] with N hf hl
  intro T ht a hne
  obtain ⟨d,hd⟩ := hne
  have ht' : T.card = 1024 := (mem_powersetCard.mp ht).2
  have hu := (slice_bounds hc he (fun _ hm => products_pos hm) hd).2
  have hd' := product_lower hl (T := T) (d := d) (by omega) (mem_filter.mp hd).1
  have hy := scale_pos c a
  have hp : 0 < Real.log N := zero_lt_one.trans_le hl
  apply separated_of_small (by positivity) (by positivity)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hy]
  linarith only [hf, hu, hd', show 0 < (Real.log N)^108 by positivity]

end
end Chowla.Paper11
