import Chowla.Arithmetic.ExtractionError

/-! Paper 11 (3) implies (1) for the selected family. We use the unique
complementary factor (d*r-h)/p on the support of the divisibility test. -/

open Finset Filter
namespace Chowla.Paper11
open Extraction
noncomputable section

def extractedTest (N h : ℕ) (D P : Finset ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ r ∈ quotientBlock N h d, γ r * extracted P (d*r-h)

theorem test_by_divisor {N : ℕ} (h : ℕ) {T : Choice} (ht : T ∈ (selected N).choices)
    (γ : ℕ → ℝ) :
    cofactorTest N h ((selected N).products T) γ =
      ∑ d ∈ products N T, ∑ r ∈ quotientBlock N h d, γ r * liouville (d*r-h) := by
  unfold cofactorTest cofactorRow
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  simp only [selected_sign ht hd, one_mul, mul_ite, mul_zero]
  rw [← sum_filter]
  have eq : (Ioc 0 (2*N+h)).filter (· ∈ quotientBlock N h d) = quotientBlock N h d := by
    ext r
    rw [mem_filter, and_iff_right_iff_imp]
    intro hr
    obtain ⟨a,b⟩ := mem_Ioc.mp hr
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt a, b.trans (Nat.div_le_self _ _)⟩
  rw [eq]

theorem extraction_error {N : ℕ} (h : ℕ) {T : Choice} (ht : T ∈ (selected N).choices)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (γ : ℕ → ℝ) (hg : ∀ r, |γ r| ≤ 1) :
    |mass P * cofactorTest N h ((selected N).products T) γ +
      extractedTest N h (products N T) P γ| ≤ deviation N h (products N T) P := by
  rw [test_by_divisor h ht, extractedTest, deviation]
  simp only [mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro r _
  let n := d*r-h
  have eq : mass P * (γ r * liouville n) + γ r * extracted P n =
      (γ r * liouville n) * (mass P - multiplicity P n) := by
    rw [mul_sub, mul_assoc (γ r) _ (multiplicity P n), signed_extraction P hp]
    ring
  rw [eq, abs_mul, abs_sub_comm]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_one₀ (hg r) (abs_nonneg _) (abs_liouville_le _)

/-- The o(N) assertion in (3) for each fixed positive exponent index. -/
def ExtractedEstimate (h : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop,
    ∀ T ∈ (selected N).choices, ∀ γ : ℕ → ℝ, (∀ r, |γ r| ≤ 1) →
      |extractedTest N h (products N T) (primes N j) γ| ≤ t * N

private theorem combine {S A X t n : ℝ} (hs : 1 ≤ S) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (he : |S * A + X| ≤ t / 2 * n * S) (hx : |X| ≤ t / 2 * n) :
    |A| ≤ t * n := by
  have h := abs_sub (S*A+X) X
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (show 0 < S by linarith)] at h
  apply le_of_mul_le_mul_left _ (show 0 < S by linarith)
  linarith only [h, he, hx, mul_le_mul_of_nonneg_left hs (mul_nonneg ht hn)]

theorem cofactor_of_extracted {h : ℕ} (hx : ExtractedEstimate h) :
    CofactorEstimate selected h := by
  intro t ht
  obtain ⟨j, hj, he⟩ := choose_exponent 1024 (half_pos ht)
  filter_upwards [he, hx j hj (t/2) (half_pos ht)] with N hb hu
  intro T hT γ hg
  exact combine hb.1 ht.le (by positivity)
    ((extraction_error h hT (primes N j) (fun _ hp => (mem_primes.mp hp).2) γ hg).trans
      (hb.2 T hT h)) (hu T hT γ hg)

theorem twoPointChowla_of_extracted (hx : ∀ h : ℕ, 0 < h → ExtractedEstimate h) :
    Chowla.TwoPointChowla :=
  twoPointChowla fun h hh => (uniformRows_iff h).mpr (cofactor_of_extracted (hx h hh))

end
end Chowla.Paper11
