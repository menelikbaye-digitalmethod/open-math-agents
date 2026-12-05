import Mathlib

/-!
# OEIS A292389: Infinitely many 2s among greedy partial XOR sums

Source: https://oeis.org/A292389

Start with XOR sum zero. At each step choose the least unused positive
integer whose XOR with the preceding partial sum is prime, as in the
source program and https://oeis.org/A292388. The conjecture says the
resulting partial sum equals 2 infinitely often.
-/

namespace OMA.S_oeis_a292389

def partialXor (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.xor (partialXor a n) (a n)

def FollowsRule (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast
    {m : ℕ | 0 < m ∧ (∀ i < n, a i ≠ m) ∧ (Nat.xor (partialXor a n) m).Prime}
    (a n)

theorem main :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Set.Infinite {n : ℕ | partialXor a (n + 1) = 2} := by
  sorry

end OMA.S_oeis_a292389
