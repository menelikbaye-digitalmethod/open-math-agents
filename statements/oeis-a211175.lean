import Mathlib

/-!
# Prime divisors in the final row of A211175

Source: https://oeis.org/A211175

Rows of this triangle list the distinct prime divisors of the composite numbers of
the form k^2 + 1 between successive primes of that form. The entry says that if
there are only finitely many such primes, the final row consists of the primes
A002144 (the primes congruent to 1 modulo 4) together with 2.

Formalization notes:
* The row endpoints are indices k of the numbers k^2 + 1. These numbers are
  strictly increasing in k, so the strict bounds correspond to the source bounds.
* An upper endpoint of top describes the row after the last prime. Its entries
  are taken from composite values only.
* Rows are represented as sets of primes. Sorting them increasingly gives the
  distinct entries in the order used in the source.
* Finiteness of the set of indices giving prime values is equivalent to
  finiteness of the prime values, since k^2 + 1 is strictly increasing.
  The claim is conditional on this finiteness.
-/

namespace OMA.S_oeis_a211175

def primeIndices : Set ℕ := {k | (k ^ 2 + 1).Prime}

def row (lower : ℕ) (upper : WithTop ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∃ k : ℕ, lower < k ∧ (k : WithTop ℕ) < upper ∧
    ¬ (k ^ 2 + 1).Prime ∧ p ∣ k ^ 2 + 1}

theorem main : primeIndices.Finite →
    ∃ last, IsGreatest primeIndices last ∧ row last ⊤ = {p : ℕ | p = 2 ∨ p.Prime ∧ p % 4 = 1} := by
  sorry

end OMA.S_oeis_a211175
