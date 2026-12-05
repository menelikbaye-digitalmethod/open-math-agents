import Mathlib

/-!
# OEIS A167485: smallest m such that n is a sum of an initial run of divisors of m

Source: https://oeis.org/A167485
Credit: Sudharsan Rajendiran

A167485(n) (offset 0) is the smallest positive integer `m` such that `n` can be expressed as the
sum of an initial subsequence of the divisors of `m` (listed in increasing order), or `0` if no such
`m` exists. The entry conjectures that `2` and `5` are the only zeros of the sequence (this would
follow from a strengthened Goldbach conjecture). We state: `n` is such a sum for some `m ≥ 1` if
and only if `n ≠ 2` and `n ≠ 5`.

Conventions: the divisors of `m` in increasing order are `(Nat.divisors m).sort (· ≤ ·)`; an initial
subsequence is `List.take j` of this list for some `j` (the empty one gives `n = 0`, matching
`a(0) = 1`).
-/

namespace OMA.S_oeis_a167485

/-- `n` is the sum of an initial run of the increasingly sorted divisors of `m`. -/
def IsInitialDivisorSum (m n : ℕ) : Prop :=
  ∃ j : ℕ, (((Nat.divisors m).sort (· ≤ ·)).take j).sum = n

theorem main : ∀ n : ℕ, (∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n) ↔ (n ≠ 2 ∧ n ≠ 5) := by
  sorry

end OMA.S_oeis_a167485
