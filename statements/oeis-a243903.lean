import Mathlib

/-!
# OEIS A243903: `n` with at least as many primes as semiprimes up to `n`

Source: https://oeis.org/A243903
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `n` such that the number of primes `≤ n` is greater than or equal
to the number of semiprimes `≤ n` (offset 1: `1, 2, …, 25, 29, 30, 31, 32, 33`). The entry notes
that the sequence is known to be finite (from the asymptotic formulas, see Landau) and states the
conjecture: there are no additional terms.

Conventions:
* A semiprime is a product of two (not necessarily distinct) primes, i.e. a number with exactly
  two prime factors counted with multiplicity: `n.primeFactorsList.length = 2`.
* The number of primes `≤ n` is `Nat.primeCounting n`; the terms are the `n ≥ 1`.
* No additional terms means that the set of terms is exactly the listed
  `{1, …, 25} ∪ {29, …, 33}`.
-/

namespace OMA.S_oeis_a243903

/-- The number of semiprimes `≤ n`. -/
def semiprimeCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun m => m.primeFactorsList.length = 2).card

/-- The conjecture stated in the entry: the terms are exactly `1, …, 25, 29, …, 33`. -/
theorem main : {n : ℕ | 1 ≤ n ∧ semiprimeCount n ≤ Nat.primeCounting n} =
    ↑(Finset.Icc 1 25 ∪ Finset.Icc 29 33) := by
  sorry

end OMA.S_oeis_a243903
