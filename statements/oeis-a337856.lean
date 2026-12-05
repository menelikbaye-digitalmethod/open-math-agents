import Mathlib

/-!
# A337856: lim a(n)/a(n-1) = 10

Source: https://oeis.org/A337856
Credit: @ivillar

Status: known result (Stefano Spezia, Mar 16 2026), as stated in the entry.

A337856 (offset 1, Stefano Spezia, Sep 27 2020): Number of positive integers with n digits that are the product of two integers ending with 6.
Data 0, 2, 20, 230, 2515, 26889, 282211, ...; a(n) is the number of n-digit numbers in A324297.

Formula section of the entry: Conjecture: lim_{n->oo} a(n)/a(n-1) = 10. The conjecture is true
since the sequence A324297 has positive asymptotic density (see Corollary 1 in Spezia link).
- Stefano Spezia, Mar 16 2026.

Formalization notes:
* A positive integer m is a product of two integers x * y with the stated final digits exactly
  when m = d * (m / d) for a divisor d of m with those final digits for d and m / d (the factors
  of a positive integer are taken positive, as in the entries). So m is counted when
  m = d * (m / d) for a divisor d with both d and m / d ending with 6.
* The positive integers with n digits are those in [10^(n-1), 10^n), and `a n` counts them.
* `main` is the limit of the ratio a(n)/a(n-1) (real quotients) as n -> oo, equal to 10.
-/

namespace OMA.S_oeis_a337856

/-- A337856(n): the number of n-digit positive integers m such that m = d * (m / d) for a divisor d with both d and m / d ending with 6. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter fun m =>
    ∃ d ∈ m.divisors, d % 10 = 6 ∧ (m / d) % 10 = 6).card

/-- The statement of the entry: lim a(n)/a(n-1) = 10. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a337856
