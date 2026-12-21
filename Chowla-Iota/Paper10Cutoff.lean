/-
Paper 10, Lemma 2. Only the quantifier step is formalized.
Block i represents j=i+2. "captured" omits j=1, a nonnegative term of Gamma.
We take exact rational scores, weights, and thresholds. No analytic estimate is
postulated as an axiom. The two mathematical inputs are theorem hypotheses.
-/
import Std

namespace Paper10

def blockSum (w : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => blockSum w n + w n

def selected (w : Nat → Rat) (s : Nat → Nat → Rat) (η : Rat) (N i : Nat) : Rat :=
  if 2 ^ (i + 3) ≤ N ∧ s i N ≤ η then w i else 0

def captured (w : Nat → Rat) (s : Nat → Nat → Rat) (η : Rat) (N : Nat) :=
  blockSum (selected w s η N) N

theorem prefix_mono (w : Nat → Rat) (hw : ∀ i, 0 ≤ w i)
    {j n : Nat} (h : j ≤ n) : blockSum w j ≤ blockSum w n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    apply Rat.le_trans ih
    change blockSum w k ≤ blockSum w k + w k
    have p : blockSum w k + 0 ≤ blockSum w k + w k := Rat.add_le_add_left.mpr (hw k)
    rwa [Rat.add_zero] at p

theorem absorb_prefix (w : Nat → Rat) (s : Nat → Nat → Rat) (η : Rat)
    (hs : ∀ i, ∃ n, ∀ N, n ≤ N → s i N ≤ η) (J : Nat) :
    ∃ n, ∀ N, n ≤ N → blockSum (selected w s η N) J = blockSum w J := by
  induction J with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := hs j
    refine ⟨max n (max m (2 ^ (j + 3))), ?_⟩
    intro N hN
    have available : 2 ^ (j + 3) ≤ N := by omega
    have good : s j N ≤ η := hm N (by omega)
    have eq : selected w s η N j = w j := ite_eq_left ⟨available, good⟩
    rw [blockSum, blockSum, hn N (by omega), eq]

/-- Every fixed block eventually passes. No common rate in i is needed. -/
theorem excludeConcentration (w : Nat → Rat) (s : Nat → Nat → Rat)
    (hw : ∀ i, 0 ≤ w i)
    (mass : ∀ R : Rat, ∃ J, R < blockSum w J)
    (η : Rat) (hs : ∀ i, ∃ n, ∀ N, n ≤ N → s i N ≤ η)
    (R : Rat) : ∃ n, ∀ N, n ≤ N → R < captured w s η N := by
  obtain ⟨J, large⟩ := mass R
  obtain ⟨n, hn⟩ := absorb_prefix w s η hs J
  refine ⟨max n J, ?_⟩
  intro N hN
  have nonneg : ∀ i, 0 ≤ selected w s η N i := by
    intro i
    unfold selected
    split
    · exact hw i
    · exact Rat.le_refl
  have lower := prefix_mono (selected w s η N) nonneg (j := J) (n := N) (by omega)
  rw [hn N (by omega)] at lower
  apply Rat.not_le.mp
  intro small
  exact (Rat.not_le.mpr large) (Rat.le_trans lower small)

/-- A bad interval must include its own left endpoint. -/
theorem no_bad_intervals (w : Nat → Rat) (s : Nat → Nat → Rat)
    (hw : ∀ i, 0 ≤ w i) (mass : ∀ R : Rat, ∃ J, R < blockSum w J)
    (η : Rat) (hs : ∀ i, ∃ n, ∀ N, n ≤ N → s i N ≤ η)
    (R : Rat) (last : Nat → Nat) (hl : ∀ N, N ≤ last N) :
    ¬ (∀ n, ∃ N, n ≤ N ∧ ∀ M, N ≤ M → M ≤ last N → captured w s η M < R) := by
  obtain ⟨n, bound⟩ := excludeConcentration w s hw mass η hs R
  intro bad
  obtain ⟨N, hN, window⟩ := bad n
  exact (Rat.not_le.mpr (bound N hN)) (Rat.le_of_lt (window N (Nat.le_refl N) (hl N)))

#print axioms excludeConcentration
#print axioms no_bad_intervals

end Paper10
