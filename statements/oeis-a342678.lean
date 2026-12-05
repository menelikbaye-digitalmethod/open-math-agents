import Mathlib

/-!
# A342678: number of base-2 lunar primes ≤ n; density tends to 1/2

Sequence A342678: a(n) is the number of base-2 lunar primes less than or equal to n.
Conjecture: base-2 lunar prime density approaches 0.5 as n tends to infinity,
i.e. lim_{n → ∞} a(n)/n = 0.5 (see Comments section in A342676).

Lunar ("dismal") arithmetic in base 2 (Applegate, LeBrun, Sloane, arXiv:1107.1130):
addition is digitwise max and multiplication of digits is digitwise min, with no
carries. In binary, max is OR and min is AND, so the k-th binary digit of the
lunar product r ⊙ s is the OR, over all i + j = k, of (bit i of r) AND (bit j of s).
A base-2 lunar prime is a number ≠ 1 that is not a lunar product of two numbers
other than the multiplicative unit 1.

First values of a(n) (n = 1, 2, ...): 0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 6, 6, 6, 6,
7, 7, 8, 8, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15,
16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20,
20, 20, 21, 21, 22, 22, 23, 23, 24, ...
The base-2 lunar primes are 2, 3, 5, 9, 11, 13, 17, 19, 23, 25, 29, 33, 35, 37, ...
Source: https://oeis.org/A342678
Formalization: @ComblocMarket
-/

namespace OMA.S_oeis_a342678
open Filter Topology

/-- Base-2 lunar ("dismal") multiplication: the k-th binary digit of `r ⊙ s` is
the OR over all `i + j = k` of `(bit i of r) AND (bit j of s)`. Bits above
`log2 r + log2 s` are all zero, so the sum is over a finite range. The
existential is bounded to `i, j ≤ k`, which is enough since `i + j = k`. -/
def lunarMul (r s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Nat.log2 r + Nat.log2 s + 2),
    if ∃ i ∈ Finset.range (k + 1), ∃ j ∈ Finset.range (k + 1),
        i + j = k ∧ r.testBit i = true ∧ s.testBit j = true then 2 ^ k else 0

/-- A base-2 lunar prime is a number other than 1 that cannot be written as a
lunar product of two numbers neither of which is the unit 1. The factors are
bounded by `n`: a lunar product of two positive numbers is at least each factor
(its highest binary digit sits at position `log2 r + log2 s`), so any
factorisation of `n` has both factors `≤ n`. -/
def IsLunarPrime (n : ℕ) : Prop :=
  n ≠ 1 ∧ ∀ r ∈ Finset.range (n + 1), ∀ s ∈ Finset.range (n + 1),
    lunarMul r s = n → r = 1 ∨ s = 1

/-- Decidability of lunar primality, from the bounded quantifiers above. -/
instance : DecidablePred IsLunarPrime := fun n => by
  show Decidable (n ≠ 1 ∧ ∀ r ∈ Finset.range (n + 1), ∀ s ∈ Finset.range (n + 1),
    lunarMul r s = n → r = 1 ∨ s = 1)
  infer_instance

/-- `a n` is the number of base-2 lunar primes less than or equal to `n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter IsLunarPrime).card

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  sorry

end OMA.S_oeis_a342678
