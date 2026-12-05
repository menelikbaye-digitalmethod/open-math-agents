import Mathlib

/-!
# OEIS A220847: numerator of the fraction with Engel expansion the divisors of n

Source: https://oeis.org/A220847
Credit: Sudharsan Rajendiran

A220847(n) (offset 1) is the numerator of the fraction whose Engel expansion has the positive divisors
`d_1 < d_2 < ... < d_k` of `n` as its terms, i.e. of
`1/d_1 + 1/(d_1 d_2) + ... + 1/(d_1 d_2 ... d_k) = Sum_{d|n} 1 / Product_{d'|n, d' ≤ d} d'`.
The entry conjectures that the sequence is injective (all terms occur only once).

Conventions: the fraction is computed in `ℚ` and `a n` is its numerator `Rat.num` in lowest terms;
injectivity is stated for positive indices.
-/

namespace OMA.S_oeis_a220847

/-- The rational number with Engel expansion the divisors of `n`. -/
def engelValue (n : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors n, 1 / ∏ e ∈ (Nat.divisors n).filter (· ≤ d), (e : ℚ)

/-- A220847(n): the numerator of `engelValue n`. -/
def a (n : ℕ) : ℤ := (engelValue n).num

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → a m = a n → m = n := by
  sorry

end OMA.S_oeis_a220847
