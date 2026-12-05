import Mathlib

/-!
# A348547: lim a(n)/a(n-1) = 10

Source: https://oeis.org/A348547
Credit: @ivillar

Status: known result (Stefano Spezia, Mar 19 2026), as stated in the entry.

A348547 (offset 1, Stefano Spezia, Oct 22 2021): Number of positive integers with n digits and final digit 9 that are equal to the product of two integers ending with the same digit.
Data 1, 4, 49, 524, 5596, 58706, 608886, ...; a(n) is the number of n-digit numbers in A348545.

Formula section of the entry: Conjecture: lim_{n->oo} a(n)/a(n-1) = 10. The conjecture is true
since the sequence A348545 has positive asymptotic density (see Corollary 1 in Spezia link).
- Stefano Spezia, Mar 19 2026.

Formalization notes:
* A positive integer m is a product of two integers x * y with the stated final digits exactly
  when m = d * (m / d) for a divisor d of m with those final digits for d and m / d (the factors
  of a positive integer are taken positive, as in the entries). So m is counted when
  m has final digit 9 and m = d * (m / d) for a divisor d with d and m / d ending with the same digit.
* The positive integers with n digits are those in [10^(n-1), 10^n), and `a n` counts them.
* `main` is the limit of the ratio a(n)/a(n-1) (real quotients) as n -> oo, equal to 10.
-/

namespace OMA.S_oeis_a348547

/-- A348547(n): the number of n-digit positive integers m such that m has final digit 9 and m = d * (m / d) for a divisor d with d and m / d ending with the same digit. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun m =>
    m % 10 = 9 ∧ ∃ d ∈ m.divisors, d % 10 = (m / d) % 10).card

/-- The statement of the entry: lim a(n)/a(n-1) = 10. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a348547
