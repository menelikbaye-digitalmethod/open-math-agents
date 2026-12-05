import Mathlib

/-!
# A369898: Numbers k such that k and k + 1 each have 9 prime divisors, counted with multiplicity.

Source: https://oeis.org/A369898
Credit: @sobrien032

A046310 (https://oeis.org/A046310) lists the positive integers with exactly eight
prime factors counted with multiplicity. A046312 (https://oeis.org/A046312) lists
the corresponding positive integers with exactly nine. A369898 lists the positive
integers k for which both k and k + 1 are in A046312. Mathlib's
`ArithmeticFunction.cardFactors` counts a prime of exponent e exactly e times.
All three sequences are increasing and have OEIS offset 1,1. Indexing starts at 1,
and the first term already exceeds 1. The conjecture ranges over term values.

Dickson's conjecture is the general assertion for a finite family of integer linear
forms with positive slopes. The family is admissible when for each prime p some
parameter makes every form nonzero modulo p. Admissibility may be tested on
natural-number parameters, which represent every residue class. For an admissible
family there are infinitely many natural-number parameters giving simultaneous
positive prime values. Allowing parameter 0 has no effect on infinitude.
Taking `Int.toNat` tests positive primality because nonpositive values map to 0.

Robert Israel's conjecture in the entry is:
"If a and b are coprime terms of A046310, one of them even, then Dickson's conjecture implies there are infinitely many terms k where k/a and (k+1)/b are primes."

The quotients are exact: k = a * p and k + 1 = b * q for positive primes p and q.
The pair (a, b) is ordered, and the even term can be in either position.
-/

namespace OMA.S_oeis_a369898

/-- Membership in the set of values of A046310. -/
def isA046310 (n : ℕ) : Prop :=
  0 < n ∧ ArithmeticFunction.cardFactors n = 8

/-- Membership in the set of values of A046312. -/
def isA046312 (n : ℕ) : Prop :=
  0 < n ∧ ArithmeticFunction.cardFactors n = 9

/-- Membership in the set of values of A369898. -/
def isA369898 (k : ℕ) : Prop :=
  isA046312 k ∧ isA046312 (k + 1)

/-- Dickson's conjecture for finite families of integer linear forms. -/
def DicksonsConjecture : Prop :=
  ∀ (r : ℕ) (slope intercept : Fin r → ℤ),
    (∀ i, 1 ≤ slope i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ ((p : ℤ) ∣ slope i * n + intercept i)) →
    Set.Infinite {n : ℕ | ∀ i, (slope i * n + intercept i).toNat.Prime}

/-- The conditional infinitude assertion for each admissible ordered pair of terms. -/
theorem main :
    ∀ a b : ℕ, isA046310 a → isA046310 b → a.Coprime b → (Even a ∨ Even b) →
      DicksonsConjecture →
      Set.Infinite {k : ℕ | isA369898 k ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = a * p ∧ k + 1 = b * q} := by
  sorry

end OMA.S_oeis_a369898
