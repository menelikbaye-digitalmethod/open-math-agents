import Mathlib

/-!
# A106639: Distinguished primes

Source: https://oeis.org/A106639

Definition (from the entry): p is a distinguished prime iff together p-1, p and p+1 have
7 or fewer prime factors, counting multiple factors (formula: primes p with
Omega(p^3 - p) <= 7, Omega = A001222).

Claim (from the entry, Charles R Greathouse IV, Apr 20 2011):
"a(1)-a(6) are the only members with fewer than 7 prime factors between p-1, p, and p+1."

Formalization notes.
* Offset 1; the data begins 2, 3, 5, 7, 11, 13, 19, 23, ..., so a(1)-a(6) are
  2, 3, 5, 7, 11, 13.
* The number of prime factors of p-1, p and p+1 together, counted with multiplicity, is
  `cardFactors ((p - 1) * p * (p + 1))` (`ArithmeticFunction.cardFactors`); for a prime p we have
  p >= 2, so the natural number subtraction p - 1 does not truncate.
* `distinguished p` is the membership predicate of the sequence. The claim says: a member
  p has fewer than 7 such prime factors exactly when p is one of a(1)-a(6).
-/

namespace OMA.S_oeis_a106639

open ArithmeticFunction

/-- Membership in A106639: p is prime and p-1, p, p+1 together have at most 7 prime
factors counted with multiplicity. -/
def distinguished (p : ℕ) : Prop :=
  p.Prime ∧ cardFactors ((p - 1) * p * (p + 1)) ≤ 7

theorem main : ∀ p : ℕ, (distinguished p ∧ cardFactors ((p - 1) * p * (p + 1)) < 7) ↔
    p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a106639
