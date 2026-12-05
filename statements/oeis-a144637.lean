import Mathlib

/-!
# A144637: Bala's P-recurrence for column 2 of the 3-restricted Stirling numbers of the first kind

Source: https://oeis.org/A144637
Credit: @ivillar

Status: open conjecture (Peter Bala, Feb 19 2026)

A144637 (offset 0): column 2 of the triangle A144633 of 3-restricted Stirling numbers of the first kind;
data 0, 0, 1, -3, 11, -45, 175, -315, -6265, 139755, -2127125, 28153125, ...

Claim (Peter Bala, Feb 19 2026), stated in the entry without proof: P-recursive,
5*(6*n - 13)*a(n) = - 3*(24*n^2 - 88*n + 73)*a(n-1) - (3*n - 7)*(3*n - 8)*(6*n - 7)*a(n-2)
with a(1) = 0 and a(2) = 1.

Formalization: A144633 is the inverse of the exponential Riordan array of the 3-restricted Stirling
numbers of the second kind, whose column k has e.g.f. f(x)^k/k! with f(x) = x + x^2/2! + x^3/3!; so
column k of A144633 has e.g.f. B(x)^k/k!, where B is the series reversion of f. This is the entry's
E.g.f.: B(x)^2/2 where B(x) is e.g.f. for A144636 (V. Jovovic, Jan 24 2009), with
E.g.f. of A144636: Series_Reversion(x + x^2/2! + x^3/3!) (P. Bala). Over ℚ, B is the formal power
series with constant term 0 and B^3 + 3*B^2 + 6*B = 6*X (equivalently f(B) = X; these two conditions
determine B), A is determined by 2*A = B^2, and a(n) = n! * [x^n] A. The recurrence is stated for every
n ≥ 3: the claim gives a(1) = 0 and a(2) = 1 as initial values, and at n = 2 the recurrence would
involve a(0) = 0 and fails there (-5 on the left, 0 on the right).
-/

namespace OMA.S_oeis_a144637

open PowerSeries

/-- Bala's P-recurrence for A144637 (a(n) = n! [x^n] B^2/2), for every `n ≥ 3`. -/
theorem main : ∀ B A : ℚ⟦X⟧, constantCoeff B = 0 → B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X →
    2 * A = B ^ 2 → ∀ n : ℕ, 3 ≤ n →
      5 * (6 * (n : ℚ) - 13) * ((Nat.factorial n : ℚ) * coeff n A) =
        -3 * (24 * (n : ℚ) ^ 2 - 88 * (n : ℚ) + 73) * ((Nat.factorial (n - 1) : ℚ) * coeff (n - 1) A) -
        (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) * (6 * (n : ℚ) - 7) * ((Nat.factorial (n - 2) : ℚ) * coeff (n - 2) A) := by
  sorry

end OMA.S_oeis_a144637
