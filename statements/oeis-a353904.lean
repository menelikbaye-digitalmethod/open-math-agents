import Mathlib

namespace OMA.S_oeis_a353904

/-- Compare digits in their common positions, starting with the units digit.
The base-ten digit lists have no leading zeros and `zip` stops at the shorter list. -/
def DigitsDiffer (x y : ℕ) : Prop :=
  ∀ pair ∈ (Nat.digits 10 x).zip (Nat.digits 10 y), pair.1 ≠ pair.2

/-- A candidate for the next value after index `n` in the greedy sequence. -/
def IsCandidate (a : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ (∀ i ≤ n, a i ≠ k) ∧ (a n).Coprime k ∧ k ≠ a n + 1 ∧ DigitsDiffer (a n) k

/-- OEIS A353904, using zero-based indices. -/
def IsA353904 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n, IsLeast {k : ℕ | IsCandidate a n k} (a (n + 1))

/-- The greedy sequence of OEIS A353904 exists and is a permutation of the positive integers. -/
theorem main : ∃ a, IsA353904 a ∧ Function.Injective a ∧ Set.range a = Set.Ioi 0 := by
  sorry

end OMA.S_oeis_a353904
