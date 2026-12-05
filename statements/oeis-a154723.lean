import Mathlib

/-!
# A154723: Triangle read by rows in which row n lists all the pairs of noncomposite
# numbers that are equidistant from n, or only n if there are no such pairs.

Source: https://oeis.org/A154723
Credit: @prbuckley

A comment of Nathaniel Johnston (Apr 18 2011) says: if the extended Goldbach conjecture
is true, such a pair exists in row n for all n ≥ 2. The entry links to MathWorld's
Goldbach page. As in the already-merged formalization of the companion sequence A154727
(which makes the same existence claim for primes, and only for n ≥ 4), this file states
the existence claim itself, not an implication from an asymptotic form of Goldbach.

Conventions, taken from the entry's example and Maple:
- A natural number is noncomposite when it is 1 or prime (`n = 1 or isprime(n)` in the
  Maple). This is A008578, which the entry cites.
- A pair equidistant from n is a pair of noncomposites a < n < b with a + b = 2n
  (so each is the same distance n - a = b - n from n). The rows list all such values
  (e.g. row 2 is 1, 3; row 3 is 1, 5; row 5 is 3, 7). If there were no such pair, the
  row would be only n; the conjecture is that this does not happen for any n ≥ 2.
- The triangle itself (the full listing and the n = 1 row) is not restated as a theorem.
-/

namespace OMA.S_oeis_a154723

/-- `1` or a prime, i.e. a noncomposite natural number in the sense of the entry. -/
def IsNoncomposite (n : ℕ) : Prop := n = 1 ∨ n.Prime

/-- For every n ≥ 2 there is a pair of noncomposite numbers a < n < b equidistant
from n, i.e. a + b = 2n. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  sorry

end OMA.S_oeis_a154723
