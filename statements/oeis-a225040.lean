import Mathlib

/-!
# OEIS A225040: positions of the primes in Shevelev's sieve sequence A225039

Source: https://oeis.org/A225040
Credit: Sudharsan Rajendiran

A225040(n) is the position of prime(n) in A225039, and 0 if prime(n) does not occur there.
A225039 starts 2, 3, 5 and continues with the numbers left by an Eratosthenes-like sieve applied
to the sequence A225017(m), m >= 1, the odd part of the digit sum of 5^m with all factors 5
removed (ones are discarded, and each surviving term removes its later multiples, in particular
its later repetitions). Vladimir Shevelev conjectured (Apr 2013) that all terms of A225040 are
positive, i.e. every prime occurs in A225039.

Formalization conventions: 2, 3 and 5 occur in A225039 by definition. A prime p > 5 is never a
multiple of an earlier surviving term other than p itself (surviving terms are greater than 1),
so p occurs in A225039 exactly when p = A225017(m) for some m >= 1. We therefore state the
conjecture as: every prime p > 5 equals A225017(m) for some m >= 1. We checked in Python that
the sieve reproduces the listed terms of A225039 and that every prime below 400 occurs.
-/

namespace OMA.S_oeis_a225040

/-- The odd part of `s` with all factors `5` removed. -/
def oddFiveFree (s : ℕ) : ℕ :=
  s / (2 ^ s.factorization 2 * 5 ^ s.factorization 5)

/-- A225017(m): the odd part of the decimal digit sum of `5^m`, divided by the largest possible
power of `5`. -/
def A225017 (m : ℕ) : ℕ :=
  oddFiveFree (Nat.digits 10 (5 ^ m)).sum

/-- Shevelev's conjecture that A225040 has only positive terms: every prime occurs in A225039,
equivalently every prime `p > 5` is a term A225017(m) with `m ≥ 1`. -/
theorem main : ∀ p : ℕ, p.Prime → 5 < p → ∃ m : ℕ, 1 ≤ m ∧ A225017 m = p := by
  sorry

end OMA.S_oeis_a225040
