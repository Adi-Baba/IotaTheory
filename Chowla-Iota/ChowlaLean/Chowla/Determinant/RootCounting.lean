import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Paper 11 (16). The finite local line law for a fixed prime root.
Use s = H/v in the residue field. The exceptional line is represented by none. -/

open Finset
namespace Chowla.Root
variable {p : ℕ} [Fact p.Prime]

/-- none denotes the span of (1,0), some t denotes the span of (t,1). -/
def onLine (L : Option (ZMod p)) (x y : ZMod p) : Prop :=
  match L with
  | none => y = 0
  | some t => x = t * y

def line (s u d : ZMod p) : Option (ZMod p) :=
  if u = 0 then none else some (s * (d - u⁻¹))

theorem onLine_iff {s : ZMod p} (hs : s ≠ 0) (u d x y : ZMod p) :
    onLine (line s u d) x y ↔ u * x = s * (u * d - 1) * y := by
  by_cases hu : u = 0
  · subst u
    simp [line, onLine, hs, eq_comm]
  · simp only [line, if_neg hu, onLine]
    rw [← mul_right_inj' hu]
    field_simp

theorem line_eq_some {s : ZMod p} (hs : s ≠ 0) (u d t : ZMod p) :
    line s u d = some t ↔ u ≠ 0 ∧ d = t / s + u⁻¹ := by
  by_cases hu : u = 0
  · simp [hu, line]
  · rw [line, if_neg hu, Option.some.injEq, and_iff_right hu]
    rw [mul_comm, ← eq_div_iff hs, sub_eq_iff_eq_add]

def count (s : ZMod p) (L : Option (ZMod p)) : ℕ :=
  ∑ u : ZMod p, ∑ d : ZMod p, if line s u d = L then 1 else 0

theorem count_exceptional (s : ZMod p) : count s none = p := by
  have aux (u d : ZMod p) : line s u d = none ↔ u = 0 := by
    by_cases hu : u = 0 <;> simp [line, hu]
  simp only [count, aux, sum_ite_irrel, sum_const, card_univ, ZMod.card, smul_eq_mul,
    mul_one]
  simp

theorem count_ordinary {s : ZMod p} (hs : s ≠ 0) (t : ZMod p) :
    count s (some t) = p - 1 := by
  have row (u : ZMod p) :
      (∑ d : ZMod p, if line s u d = some t then (1 : ℕ) else 0) =
      if u ≠ 0 then 1 else 0 := by
    by_cases hu : u = 0
    · simp [line, hu]
    · simp [line_eq_some hs, hu]
  unfold count
  simp only [row]
  rw [sum_boole, filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  simp

/-- Normalization is by p², the total number of ordered residue pairs. -/
theorem line_probability {s : ZMod p} (hs : s ≠ 0) (L : Option (ZMod p)) :
    (count s L : ℝ) / (p : ℝ)^2 =
      if L = none then 1 / (p : ℝ) else ((p : ℝ) - 1) / (p : ℝ)^2 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  cases L with
  | none =>
    rw [count_exceptional, if_pos rfl]
    have hp' : (0 : ℝ) < p := by positivity
    field_simp
  | some t =>
    rw [count_ordinary hs, Nat.cast_sub (show 1 ≤ p from hp)]
    simp

end Chowla.Root
