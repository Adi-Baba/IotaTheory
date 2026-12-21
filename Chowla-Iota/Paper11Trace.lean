/-
Paper 11, Section 8. Finite rational version of the restricted trace inequality.
The index list contains only the selected endpoints. The coordinate list may
contain all states, including those outside the selected endpoints. This proves
the algebraic estimate from a degree bound, not the analytic trace estimate.
-/
import Std

namespace Paper11

def total {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  match xs with
  | [] => 0
  | i :: rest => f i + total rest f

private theorem add_le {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

private theorem total_le {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ i, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i _ ih => exact add_le (h i) ih

private theorem total_add {α : Type} (xs : List α) (f g : α → Rat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total, Rat.add_zero]
  | cons i xs ih =>
    simp only [total, ih, Rat.add_assoc]
    rw [Rat.add_left_comm (g i)]

private theorem total_mul {α : Type} (xs : List α) (f : α → Rat) (a : Rat) :
    total xs (fun i => f i * a) = total xs f * a := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp only [total, ih, Rat.add_mul]

private theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons j ys ih => simp only [total, Rat.zero_add] at ih ⊢; exact ih
  | cons i xs ih => simp only [total, ih, total_add]

private theorem square (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have k := Rat.neg_le_neg h
    rw [Rat.neg_zero] at k
    have p := Rat.mul_nonneg k k
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at p

private theorem twice_product (a b : Rat) : a * b + a * b ≤ a * a + b * b := by
  have h := square (a - b)
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_neg,
      Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_comm b a] at h
  rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.neg_add]
  simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm] at h ⊢
  exact h

variable {α β : Type}

def gram (coords : List β) (u : α → β → Rat) (i j : α) : Rat :=
  total coords (fun k => u i k * u j k)

private theorem diag_nonneg (coords : List β) (u : α → β → Rat) (i : α) :
    0 ≤ gram coords u i i := by
  induction coords with
  | nil => exact Rat.le_refl
  | cons k _ ih => exact Rat.add_nonneg (square (u i k)) ih

/-- If an undirected graph covers every nonzero Gram entry and the row
    sums of its indicator are at most D, the sum of all Gram entries is at
    most D times the diagonal sum. Loops count once in the degree. -/
theorem restrictedTrace (xs : List α) (coords : List β) (u : α → β → Rat)
    (edge : α → α → Bool) (D : Rat)
    (symm : ∀ i j, edge i j = edge j i)
    (cover : ∀ i j, edge i j = false → gram coords u i j = 0)
    (degree : ∀ i, total xs (fun j => if edge i j then 1 else 0) ≤ D) :
    total xs (fun i => total xs (gram coords u i)) ≤
      D * total xs (fun i => gram coords u i i) := by
  let B := gram coords u
  let w := fun (i j : α) => (if edge i j then (1 : Rat) else 0) * B i i
  have localBound (i j : α) : B i j + B i j ≤ w i j + w j i := by
    unfold w
    rw [symm j i]
    cases e : edge i j with
    | false =>
      have bij : B i j = 0 := cover i j e
      simp [bij]
    | true =>
      simp only [↓reduceIte, Rat.one_mul]
      unfold B gram
      rw [← total_add, ← total_add]
      exact total_le coords _ _ (fun k => twice_product (u i k) (u j k))
  have rowBound (i : α) : total xs (w i) ≤ B i i * D := by
    unfold w
    rw [total_mul, Rat.mul_comm (B i i) D]
    exact Rat.mul_le_mul_of_nonneg_right (degree i) (diag_nonneg coords u i)
  have bound := total_le xs _ _ rowBound
  rw [total_mul, Rat.mul_comm _ D] at bound
  have allPairs := total_le xs _ _ (fun i => total_le xs _ _ (localBound i))
  simp only [total_add] at allPairs
  rw [← swap xs xs w] at allPairs
  have twice := Rat.le_trans allPairs (add_le bound bound)
  have pos : (0 : Rat) < 1 + 1 := by
    have h := Rat.natCast_pos.mpr (show 0 < (1 : Nat) + 1 by decide)
    rw [Rat.natCast_add] at h
    exact h
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]
  exact twice

#print axioms restrictedTrace

end Paper11
