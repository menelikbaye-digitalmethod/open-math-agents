import Mathlib

/-!
# A038664: a(n)-th and (a(n)+1)-st primes are the first pair of primes that
differ by exactly 2n; a(n) = -1 if no such pair of primes exists.

Source: https://oeis.org/A038664
Credit: @Mingjaam

The source conjectures (comment: "Does anyone know of a proof that a(n) is
defined for all natural numbers n, i.e., f: n -> prime(n+1) - prime(n) is a
surjective map from N-{1} -> E, where N, E are the sets of natural numbers
and even numbers, respectively?") that every positive even number occurs as
the gap between two consecutive primes. Reading used here: for every n >= 1
there are consecutive primes differing by exactly 2*n.
-/

namespace OMA.S_oeis_a038664

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧
      ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q := by
  sorry

end OMA.S_oeis_a038664
