import Mathlib

/-!
# A322300: a(n) is the least k such that A001222(k)=n and A001222(k+1)=n+1.

Source: https://oeis.org/A322300
Credit: @sobrien032

Robert Israel and J. M. Bergot, December 2, 2018. The first component of the
OEIS offset (0,2) gives the starting index n = 0. The second component records
the position of the first listed term whose magnitude exceeds 1, with positions
counted from 1. A001222 has offset 1 and is the number of prime factors of a
positive integer counted with multiplicity, with A001222(1) = 0.
Here `ArithmeticFunction.cardFactors` gives that count. The predicate
`qualifies n k` requires a positive integer k with those counts at k and k+1.
The sequence `a n` returns the least such k as `some k` when one exists and
`none` otherwise.

Revision #29 states the conjecture:
"Dickson's conjecture implies that a(n) exists for each n."

The positive-index claim follows from Abdelmadjid Boudaoud (2006),
Theorem 3.1 (https://doi.org/10.5802/ambp.215), using shifts 1 and 2.

Dickson's conjecture is used in its standard finite-family form
(https://arxiv.org/abs/0906.3850v3, Section 1). For any nonempty finite family
of affine forms with integer coefficients and positive slopes, suppose that
for each prime p there is an integer t at which none of the forms is divisible
by p. Then the forms are simultaneously positive primes at arbitrarily large
natural t. The prime-by-prime condition expresses the absence of a fixed prime
divisor of the product of the forms. Applying `Nat.Prime` to the integer
value's `toNat` enforces positive primality, since nonpositive values give 0.
-/

namespace OMA.S_oeis_a322300

/-- Every admissible finite family of positive-slope integer affine forms takes
simultaneously prime values at arbitrarily large natural inputs. -/
def Dickson : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ (slope intercept : Fin s → ℤ),
    (∀ i, 0 < slope i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ slope i * t + intercept i) →
    ∀ bound : ℕ, ∃ t : ℕ, bound ≤ t ∧
      ∀ i, ((slope i * (t : ℤ) + intercept i).toNat).Prime

/-- The candidates for A322300(n) are positive and use multiplicity at both inputs. -/
def qualifies (n k : ℕ) : Prop :=
  0 < k ∧ ArithmeticFunction.cardFactors k = n ∧
    ArithmeticFunction.cardFactors (k + 1) = n + 1

open Classical in
/-- The least candidate when the term is defined. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if h : ∃ k, qualifies n k then some (Nat.find h) else none

/-- Under Dickson's conjecture every index starting at 0 has a term. -/
theorem main : Dickson → ∀ n : ℕ, ∃ k : ℕ, a n = some k := by
  sorry

end OMA.S_oeis_a322300
