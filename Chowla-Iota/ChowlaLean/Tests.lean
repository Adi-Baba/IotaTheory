import Chowla

/-! Endpoint, sign, common-factor and biased-line regressions. -/

open Chowla

-- Regression on the exact dependency of the specialized theorem.
example (rows : ∀ h : ℕ, 0 < h → Paper11.UniformRows h) :
    ∀ h : ℕ, 0 < h →
      Filter.Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Ioc 0 N, liouville n * liouville (n + h)) / (N : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
  Paper11.twoPointChowla rows

-- Both bounds must refer to the same explicit rational-arc kernel.
open Paper11 in
example (major_bound : ∀ h : ℕ, 0 < h → MajorEstimate (arcKernel h))
    (minor_bound : ∀ h : ℕ, 0 < h → MinorEstimate h (arcKernel h)) :
    ∀ h : ℕ, 0 < h →
      Filter.Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Ioc 0 N, liouville n * liouville (n + h)) / (N : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
  twoPointChowla_of_arcs major_bound minor_bound

-- The box estimate alone supplies the original absolute row bound.
example (h : ℕ) (boxes : Paper11.BoxEstimate h) : Paper11.UniformRows h :=
  (Paper11.uniformRows_iff h).mpr (Paper11.cofactor_of_extracted
    (Paper11.extracted_of_boxes boxes))

-- d = 3, h = 2. Exactly the cofactors 3 and 4 give n in (5,10].
example : 2 ∉ quotientBlock 5 2 3 ∧ 3 ∈ quotientBlock 5 2 3 ∧
    4 ∈ quotientBlock 5 2 3 ∧ 5 ∉ quotientBlock 5 2 3 := by decide

-- Multiplicity counts distinct prime divisors, even at square factors.
example : Extraction.multiplicity {2, 3, 5} 12 = 2 := by
  rw [Extraction.multiplicity, Finset.sum_boole]
  exact_mod_cast (show (({2, 3, 5} : Finset ℕ).filter (· ∣ 12)).card = 2 by decide)

example : liouville 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, liouville_mul, liouville_prime Nat.prime_two]
  norm_num

-- The shift and divisor share a factor. The two hits are 90 and 120.
example : Extraction.count 60 6 6 5 = 2 := by
  rw [Extraction.count, Finset.sum_boole]
  exact_mod_cast (show ((quotientBlock 60 6 6).filter (fun r => 5 ∣ 6*r-6)).card = 2 by decide)

-- For the diagonal, repeated primes reduce to the original modulus.
example (N h d p : ℕ) : Extraction.count N h d (p.lcm p) = Extraction.count N h d p := by
  simp

-- Shift 2 and determinant -4 give j = 2, so j + d - e = 0.
open Paper11 in
example (N : ℕ) (Y : ℝ) :
    deltaKernel 2 (arcKernel 2 N Y) 3 5 4 8 = scaledDelta N Y 3 5 2 :=
  delta_scaled N Y (by decide) (by decide)

-- The determinant -7 is off the lattice for shift 2.
open Paper11 in
example (N : ℕ) (Y : ℝ) : deltaKernel 2 (arcKernel 2 N Y) 3 5 4 9 = 0 :=
  delta_off_lattice N Y (by decide)

-- The bump includes the two inner endpoints and vanishes at the outer ones.
open Paper11 in
example : cutoff (-2) = 1 ∧ cutoff 3 = 0 :=
  ⟨cutoff_one (by norm_num), cutoff_zero (by norm_num)⟩

-- A common factor can give an equality with no integer cofactor.
example : 6 * (1 + 1) = 4 * (2 + 1) ∧ ¬ ∃ r : ℕ, 1 + 1 = 4 * r ∧ 2 + 1 = 6 * r :=
  Determinant.spurious_match

-- The two fibers have different cardinalities.
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : Root.count (1 : ZMod 5) none = 5 := Root.count_exceptional _
example : Root.count (1 : ZMod 5) (some 0) = 4 := by
  rw [Root.count_ordinary one_ne_zero]
end
