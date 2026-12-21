import Chowla.Arithmetic.DivisorVariance

/-! Finite part of Paper 11 §2. The extracted primes are counted once per
distinct divisor, including when their square divides the argument. -/

open Finset
namespace Chowla.Extraction
noncomputable section

def multiplicity (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0

def extracted (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then liouville (n / p) else 0

theorem signed_extraction (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    liouville n * multiplicity P n = -extracted P n := by
  unfold multiplicity extracted
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro p h
  by_cases hd : p ∣ n
  · have he := liouville_mul p (n / p)
    rw [Nat.mul_div_cancel' hd, liouville_prime (hp p h), neg_one_mul] at he
    simp [hd, he]
  · simp [hd]

/-- A finite squared replacement error. Apply with n i = d*r - h and
    ω i the product of the divisor coefficient and the cofactor test. -/
theorem replacement_sq {ι : Type} (s : Finset ι) (n : ι → ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (ω : ι → ℝ) (hw : ∀ i ∈ s, |ω i| ≤ 1) (S : ℝ) :
    (S * (∑ i ∈ s, ω i * liouville (n i)) + ∑ i ∈ s, ω i * extracted P (n i)) ^ 2 ≤
    (s.card : ℝ) * ∑ i ∈ s, (multiplicity P (n i) - S) ^ 2 := by
  have identity :
      S * (∑ i ∈ s, ω i * liouville (n i)) + ∑ i ∈ s, ω i * extracted P (n i) =
        ∑ i ∈ s, (ω i * liouville (n i)) * (S - multiplicity P (n i)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [mul_sub, mul_assoc (ω i) _ (multiplicity P _), signed_extraction P hp]
    ring
  have diag : (∑ i ∈ s, (ω i * liouville (n i)) ^ 2) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        have hab : |ω i * liouville (n i)| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (hw i hi) (abs_nonneg _) (abs_liouville_le _)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans (by simp)
      _ = _ := by simp
  rw [identity]
  apply (sum_mul_sq_le_sq_mul_sq s (fun i => ω i * liouville (n i))
    (fun i => S - multiplicity P (n i))).trans
  simp_rw [sub_sq_comm S]
  exact mul_le_mul_of_nonneg_right diag (sum_nonneg fun _ _ => sq_nonneg _)

end
end Chowla.Extraction
