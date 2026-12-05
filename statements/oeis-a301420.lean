import Mathlib

/-!
# A301420: Sums of positive coefficients in generalized Chebyshev polynomials of the first kind, for a family of 5 data.

Source: https://oeis.org/A301420

Formalizes the OEIS conjecture: a(n+14) = 7*a(n+13) - a(n+12) - 6*a(n+11) + 2*a(n+10) - a(n+9) + 4*a(n+8) + a(n+7) + 4*a(n+5) + 2*a(n+4) - a(n+3) - 5*a(n+2) - 4*a(n+1) - a(n).

Conventions: offset 1; values in ℤ; the definition uses the first 14 listed terms and the conjectured recurrence.
-/

namespace OMA.S_oeis_a301420

/-- `a(1..14)` are the listed terms; `a(n+15)` follows the conjectured recurrence. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 31
  | 4 => 205
  | 5 => 1376
  | 6 => 9251
  | 7 => 62210
  | 8 => 418361
  | 9 => 2813485
  | 10 => 18920751
  | 11 => 127242501
  | 12 => 855708865
  | 13 => 5754662616
  | 14 => 38700243965
  | (k + 15) => 7 * a (k + 14) - a (k + 13) - 6 * a (k + 12) + 2 * a (k + 11) - a (k + 10)
      + 4 * a (k + 9) + a (k + 8) + 4 * a (k + 6) + 2 * a (k + 5) - a (k + 4)
      - 5 * a (k + 3) - 4 * a (k + 2) - a (k + 1)

/-- `a(n+14) = 7*a(n+13) - a(n+12) - 6*a(n+11) + 2*a(n+10) - a(n+9) + 4*a(n+8) + a(n+7) + 4*a(n+5) + 2*a(n+4) - a(n+3) - 5*a(n+2) - 4*a(n+1) - a(n)` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a (n + 14) = 7 * a (n + 13) - a (n + 12) - 6 * a (n + 11) + 2 * a (n + 10) - a (n + 9)
      + 4 * a (n + 8) + a (n + 7) + 4 * a (n + 5) + 2 * a (n + 4) - a (n + 3)
      - 5 * a (n + 2) - 4 * a (n + 1) - a n := by
  sorry

end OMA.S_oeis_a301420
