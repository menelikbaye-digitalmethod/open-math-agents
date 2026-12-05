import Mathlib

/-!
# A383780: a(n) is the number of n-digit terms in A383779

Source: https://oeis.org/A383780
Credit: @Cameron-Lyons

A383779 (OEIS, verbatim): "Primes where successively deleting the least significant digit yields
a sequence that alternates between a prime and a nonprime at every step until a single-digit
number remains." Examples (verbatim): "211 is a term since 211 is a prime, 21 is a nonprime, and 2
is a prime; 23 is not a term since 23 and 2 are both prime."

Conjecture (verbatim in A383780): "Conjecture: A383779 is finite, since after the first two terms
here, the ratios between successive odd terms and the ratios between successive even terms are
quickly decreasing." - Michael S. Branicky, May 11 2025.

`main` states this conjecture: the set of terms of A383779 is finite (equivalently, `a(n) = 0`
for all large `n`).

## Encoding

* Deleting the `i` least significant digits of `p` gives `p / 10 ^ i`; for a number with `L`
  decimal digits the successive numbers are `p / 10 ^ i` for `i < L`, the last one being the
  leading digit. Starting from the prime `p` (`i = 0`), they alternate prime / nonprime exactly
  when `p / 10 ^ i` is prime iff `i` is even.
-/

namespace OMA.S_oeis_a383780

/-- `p` is a term of A383779. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∀ i < (Nat.digits 10 p).length, ((p / 10 ^ i).Prime ↔ Even i)

/-- Branicky's conjecture: A383779 is finite. -/
theorem main : {p : ℕ | IsTerm p}.Finite := by
  sorry

end OMA.S_oeis_a383780
