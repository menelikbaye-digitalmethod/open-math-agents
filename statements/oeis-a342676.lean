import Mathlib

/-!
# A342676: number of base-10 lunar primes ≤ n; density tends to 9/10

Sequence A342676: a(n) is the number of lunar primes less than or equal to n.
Conjecture 1: Base 10 lunar prime density approaches 0.9 as n tends to infinity,
or lim_{n → ∞} a(n)/n = 0.9.

Lunar ("dismal") arithmetic in base 10 (Applegate, LeBrun, Sloane, arXiv:1107.1130):
addition is digitwise max and multiplication of digits is digitwise min, with no
carries. The k-th decimal digit of the lunar product r ⊙ s is the max, over all
i + j = k, of min (digit i of r) (digit j of s). The multiplicative unit is 9:
9 ⊙ n = n for every n. A base-10 lunar prime is a number other than 1 and 9 that
is not a lunar product of two numbers neither of which is the unit 9.

The factors of n are bounded by 10 * n: a lunar product of two positive numbers
has exactly (digits r + digits s - 1) digits, since its top digit is
min (top digit r) (top digit s) ≥ 1, so each factor has at most as many digits
as n, hence is < 10 ^ digits n ≤ 10 * n.

First values of a(n) (n = 1, 2, ...): 0, 0, ..., 0, 1, 1, ..., 1, 2, 2, ..., 2, 3, ...
with a(18) = 0, a(19) = 1, a(29) = 2, a(100) = 18, a(1000) = 99, a(10000) = 1638.
The base-10 lunar primes begin 19, 29, 39, 49, 59, 69, 79, 89, 90, 91, ..., 99, 109, ...
Source: https://oeis.org/A342676
Formalization: @ComblocMarket
-/

namespace OMA.S_oeis_a342676
open Filter Topology

/-- The k-th decimal digit of the lunar product `r ⊙ s`: the max over `i + j = k`
of `min (digit i of r) (digit j of s)`. -/
def lunarDigit (r s k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun i =>
    min ((Nat.digits 10 r).getD i 0) ((Nat.digits 10 s).getD (k - i) 0)

/-- Base-10 lunar ("dismal") multiplication: digitwise min of digits, combined
with digitwise max, no carries. Digits above `log10 r + log10 s` are all zero,
so the sum is over a finite range. -/
def lunarMul (r s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Nat.log 10 r + Nat.log 10 s + 2), lunarDigit r s k * 10 ^ k

/-- A base-10 lunar prime is a number other than 1 and the unit 9 that cannot be
written as a lunar product of two numbers neither of which is the unit 9. The
factors are bounded by `10 * n`: see the file header. -/
def IsLunarPrime (n : ℕ) : Prop :=
  n ≠ 1 ∧ n ≠ 9 ∧ ∀ r ∈ Finset.range (10 * n + 1), ∀ s ∈ Finset.range (10 * n + 1),
    lunarMul r s = n → r = 9 ∨ s = 9

/-- Decidability of lunar primality, from the bounded quantifiers above. -/
instance : DecidablePred IsLunarPrime := fun n => by
  show Decidable (n ≠ 1 ∧ n ≠ 9 ∧ ∀ r ∈ Finset.range (10 * n + 1),
    ∀ s ∈ Finset.range (10 * n + 1), lunarMul r s = n → r = 9 ∨ s = 9)
  infer_instance

/-- `a n` is the number of base-10 lunar primes less than or equal to `n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter IsLunarPrime).card

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 10)) := by
  sorry

end OMA.S_oeis_a342676
