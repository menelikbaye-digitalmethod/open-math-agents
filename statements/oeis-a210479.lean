import Mathlib

/-!
# A210479: Infinitely many prime sandwiches between practical numbers

Source: https://oeis.org/A210479

A natural number `n` is practical when every positive integer at most `n` is a sum of distinct
divisors of `n`. The entry defines a sandwich of the first kind to be a triple
`{p - 1, p, p + 1}` in which `p` is prime and both neighbors are practical. Zhi-Wei Sun
conjectured that there are infinitely many such sandwiches.

## Formalization choices

* A natural number is practical exactly when each `1 <= m <= n` is the sum of a subset of its
  divisors.
* The sequence consists of the middle primes of the sandwiches.
* The set is indexed by natural-number primes, so `p - 1` is the ordinary predecessor of `p`.
-/

namespace OMA.S_oeis_a210479

/-- Every positive integer at most `n` is a sum of distinct divisors of `n`. -/
def IsPractical (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ ∑ d ∈ s, d = m

/-- The conjecture recorded in A210479. -/
theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ IsPractical (p - 1) ∧ IsPractical (p + 1)} := by
  sorry

end OMA.S_oeis_a210479
