import Mathlib

/-!
# A348549: lim a(n)/a(n-1) = 10

Source: https://oeis.org/A348549
Credit: @ivillar

Status: known result (Stefano Spezia, Mar 16 2026), as stated in the entry.

A348549 (offset 1, Stefano Spezia, Oct 22 2021): Number of positive integers with n digits that are
the product of two integers ending with 8. Data 0, 1, 14, 195, 2200, 24013, ...; a(n) is the number
of n-digit numbers in A348548.

Formula section of the entry: Conjecture: lim_{n->oo} a(n)/a(n-1) = 10. The conjecture is true
since the sequence A348548 has positive asymptotic density (see Corollary 1 in Spezia link).
- Stefano Spezia, Mar 16 2026.

Formalization notes:
* A positive integer m is a product x * y of two integers ending with 8 exactly when
  m = d * (m / d) for a divisor d of m with both d and m / d ending with 8 (the factors of a
  positive integer are taken positive, as in the entry).
* The positive integers with n digits are those in [10^(n-1), 10^n), and `a n` counts them.
* `main` is the limit of the ratio a(n)/a(n-1) (real quotients) as n -> oo, equal to 10.
-/

namespace OMA.S_oeis_a348549

/-- A348549(n): the number of n-digit positive integers m = d * (m / d) with d and m / d ending
with 8. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun m =>
    ∃ d ∈ m.divisors, d % 10 = 8 ∧ (m / d) % 10 = 8).card

/-- The statement of the entry: lim a(n)/a(n-1) = 10. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a348549
