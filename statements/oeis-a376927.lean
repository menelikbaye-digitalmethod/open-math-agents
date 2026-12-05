import Mathlib

/-!
# A376927: totients whose inverses split into ordered pairs (x, 2x)

Source: https://oeis.org/A376927
Credit: @max-otc

Conjecture (from the comments): n belongs to the sequence (offset 1) iff the number of totient
inverses of n is even and every odd inverse lies in the lower half of the sorted list of inverses.
Conventions: n ≥ 1. 'Lower half' is read as: an odd inverse m has fewer than (count / 2) smaller
inverses, i.e. it is among the first count/2 elements. The sequence is the set of n whose inverse
set can be written as the disjoint union of A and 2*A for some set A.
-/

namespace OMA.S_oeis_a376927

/-- The set of totient inverses of n. -/
def S (n : ℕ) : Set ℕ := {m | Nat.totient m = n}

/-- The inverses of n separate into ordered pairs (x, 2x) with no remainder. -/
def P (n : ℕ) : Prop :=
  ∃ A : Set ℕ, A ⊆ S n ∧ (∀ x ∈ A, 2 * x ∈ S n) ∧
    Disjoint A ((fun x => 2 * x) '' A) ∧ S n = A ∪ (fun x => 2 * x) '' A

theorem main : ∀ n : ℕ, 1 ≤ n →
    (P n ↔ (Even (S n).ncard ∧
      ∀ m ∈ S n, Odd m → (S n ∩ {k | k < m}).ncard < (S n).ncard / 2)) := by
  sorry

end OMA.S_oeis_a376927
