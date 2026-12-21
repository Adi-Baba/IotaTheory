import Chowla.Arithmetic.MovingBands
import Mathlib.Algebra.BigOperators.Associated

/-! Unique representation and reciprocal mass for Paper 11 §1. -/

open Finset
namespace Chowla.Paper11
noncomputable section

theorem band_separation {N i j p q : ℕ} (hN : 1 ≤ Real.log N) (hij : i < j)
    (hp : p ∈ band N i) (hq : q ∈ band N j) : p < q := by
  have hle : 8 * width N i ≤ width N j := by
    unfold width
    rw [← mul_assoc]
    have h0 := Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 1 / 12)
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans h0)
    calc
      _ ≤ (64 : ℝ) ^ (i+1) := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (by norm_num : (8 : ℝ) ≤ 64) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hij
  have h := ((mem_band.mp hp).1.2.trans (Real.exp_le_exp.mpr hle)).trans_lt (mem_band.mp hq).1.1
  exact_mod_cast h

theorem same_band {N i j p : ℕ} (hN : 1 ≤ Real.log N) (hi : p ∈ band N i)
    (hj : p ∈ band N j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl p (band_separation hN h hi hj)).elim
  · exact h
  · exact (lt_irrefl p (band_separation hN h hj hi)).elim

theorem product_injective {N : ℕ} (hN : 1 ≤ Real.log N) (T : Choice) :
    Set.InjOn (fun f : (i : ℕ) → i ∈ T → ℕ => ∏ i ∈ T.attach, f i.val i.property)
      ↑(T.pi (band N)) := by
  intro f hf g hg he
  change (∏ i ∈ T.attach, f i.val i.property) = ∏ i ∈ T.attach, g i.val i.property at he
  funext i hi
  have hp := (mem_band.mp (mem_pi.mp hf i hi)).2
  have hd : f i hi ∣ ∏ j ∈ T.attach, g j.val j.property := by
    rw [← he]
    exact dvd_prod_of_mem (fun j : ↥T => f j.val j.property) (mem_attach T ⟨i, hi⟩)
  obtain ⟨j, _, hdj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hj := mem_pi.mp hg j.val j.property
  have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_band.mp hj).2).mp hdj
  have hij := same_band hN (mem_pi.mp hf i hi) (heq.symm ▸ hj)
  subst i
  exact heq

def bandMass (N i : ℕ) : ℝ := ∑ p ∈ band N i, (p : ℝ)⁻¹

theorem product_mass {N : ℕ} (hN : 1 ≤ Real.log N) (T : Choice) :
    (∑ d ∈ products N T, (d : ℝ)⁻¹) = ∏ i ∈ T, bandMass N i := by
  unfold products bandMass
  rw [sum_image (product_injective hN T), prod_sum]
  apply sum_congr rfl
  intro f _
  rw [Nat.cast_prod, prod_inv_distrib]

theorem family_mass_lower {N K : ℕ} (hN : 1 ≤ Real.log N) {c : ℝ} (hc : 0 < c)
    (lower : ∀ i ∈ eligible N, c ≤ bandMass N i) :
    c ^ K * ((family K N).choices.card : ℝ) ≤ (family K N).mass := by
  rw [DivisorFamily.mass_by_choice, mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro T hT
  obtain ⟨hs, he⟩ := mem_powersetCard.mp hT
  change c ^ K ≤ ∑ d ∈ products N T, (d : ℝ)⁻¹
  rw [product_mass hN T, ← he, ← prod_const]
  exact prod_le_prod (fun _ _ => hc.le) (fun i hi => lower i (hs hi))

end
end Chowla.Paper11
