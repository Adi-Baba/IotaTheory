import Chowla.Arithmetic.PrimeBands
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The actual bands in Paper 11 §1. Index zero corresponds to the paper's
first band. No assertion about the mass of the primes is used here. -/

open Finset
namespace Chowla.Paper11
noncomputable section

def width (N i : ℕ) : ℝ := 64 ^ i * (Real.log N) ^ ((1 : ℝ) / 12)

def eligible (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => 8 * width N i ≤ (Real.log N) ^ ((1 : ℝ) / 4)

/-- The finite search range loses no eligible bands once log N ≥ 1. -/
theorem mem_eligible {N i : ℕ} (hN : 1 ≤ Real.log N) :
    i ∈ eligible N ↔ 8 * width N i ≤ (Real.log N) ^ ((1 : ℝ) / 4) := by
  rw [eligible, mem_filter, mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  have hw : (64 : ℝ) ^ i ≤ width N i := by
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_rpow hN (by norm_num)
  have hi : (i : ℝ) < 64 ^ i := by
    exact_mod_cast (Nat.lt_pow_self (n := i) (a := 64) (by decide))
  have hu := (Real.rpow_le_self_of_one_le hN (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans
    (Real.log_le_self (by positivity : 0 ≤ (N : ℝ)))
  have : (i : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) i]
  exact_mod_cast this

def band (N i : ℕ) : Finset ℕ :=
  (Ioc ⌊Real.exp (width N i)⌋₊ ⌊Real.exp (8 * width N i)⌋₊).filter Nat.Prime

theorem mem_band {N i p : ℕ} :
    p ∈ band N i ↔
      (Real.exp (width N i) < p ∧ (p : ℝ) ≤ Real.exp (8 * width N i)) ∧ p.Prime := by
  rw [band, mem_filter, mem_Ioc, Nat.floor_lt (Real.exp_pos _).le,
    Nat.le_floor_iff (Real.exp_pos _).le]

/-- A product is formed using exactly one prime for each member of T. -/
def products (N : ℕ) (T : Choice) : Finset ℕ :=
  (T.pi (band N)).image fun f => ∏ i ∈ T.attach, f i.val i.property

theorem products_pos {N : ℕ} {T : Choice} {d : ℕ} (hd : d ∈ products N T) : 0 < d := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hd
  apply prod_pos
  intro i _
  exact (mem_band.mp (mem_pi.mp hf i.val i.property)).2.pos

private theorem sign_prod {α : Type} (s : Finset α) (f : α → ℕ) :
    liouville (∏ i ∈ s, f i) = ∏ i ∈ s, liouville (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, liouville_mul, ih]

theorem product_sign {N : ℕ} {T : Choice} {d : ℕ} (hd : d ∈ products N T) :
    liouville d = (-1 : ℝ) ^ T.card := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hd
  rw [sign_prod]
  calc
    _ = ∏ _i ∈ T.attach, (-1 : ℝ) := by
      apply prod_congr rfl
      intro i _
      exact liouville_prime (mem_band.mp (mem_pi.mp hf i.val i.property)).2
    _ = _ := by rw [prod_const, card_attach]

def family (K N : ℕ) : DivisorFamily where
  choices := (eligible N).powersetCard K
  products := products N
  positive := fun _ _ _ hd => products_pos hd

def selected : ℕ → DivisorFamily := family 1024

theorem selected_sign {N : ℕ} {T : Choice} (hT : T ∈ (selected N).choices)
    {d : ℕ} (hd : d ∈ (selected N).products T) : liouville d = 1 := by
  have hc : T.card = 1024 := (mem_powersetCard.mp hT).2
  rw [product_sign (N := N) (T := T) hd, hc]
  norm_num

end
end Chowla.Paper11
