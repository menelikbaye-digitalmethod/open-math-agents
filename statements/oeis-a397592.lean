import Mathlib

/-!
# A397592: G.f. A(x) such that the sum of the first n coefficients in A(x/n)^n equals 2^(n-1) for
n >= 1.

Source: https://oeis.org/A397592
Credit: @Squee451

Data (offset 0): 1, 1, 5, 54, 898, 19917, 548044, 17940677, 680086642, 29294681995, ...

Conjecture (in the entry's comments; the entry is by Paul D. Hanna, Jul 10 2026): for n > 3,
a(n) is odd iff n is of the form 2^k-1 or 2^k+1 (k > 1).
(In the data the odd terms of index greater than 3 are a(5), a(7) and a(9).)

Conventions.
* `A` is a formal power series over ℚ; `A(x/n)` is `PowerSeries.rescale (1/n) A`, whose
  coefficient of `x^k` is `a(k) / n^k`, and "the first n coefficients" are those of
  `x^0, ..., x^(n-1)`.
* The defining property for all `n ≥ 1` determines the series (the equation for `n` gives
  `a(n-1)` from the earlier coefficients); the statement is made for every series with the
  property.
* The coefficients are rational numbers a priori; "a(n) is odd" means that `a(n)` equals an odd
  integer.
-/

namespace OMA.S_oeis_a397592

open PowerSeries in
theorem main : ∀ A : PowerSeries ℚ,
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, coeff k ((rescale (1 / (n : ℚ)) A) ^ n) = 2 ^ (n - 1)) →
    ∀ n : ℕ, 3 < n →
      ((∃ z : ℤ, coeff n A = (z : ℚ) ∧ Odd z) ↔
        ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k + 1)) := by
  sorry

end OMA.S_oeis_a397592
