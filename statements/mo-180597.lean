import Mathlib

/-!
# What is the density of the reciprocal of the set of cubes?

Source: https://mathoverflow.net/questions/180597
Credit: @zarnab222-dev

The source takes the series 1+x+x^8+x^27+... (the indicator series of the cubes 0, 1, 8, 27, ...), its
reciprocal 1-x+x^2-x^3+x^4-x^5+x^6-x^7+x^9-2x^10+3x^11..., and the set of n for which x^n has an odd
coefficient, which it asserts begins 0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 16, 19, 20, 23, 29, 32, 34, 35,
37, 45, 47, 48, 49, 53, 54, 57, 58, 67, 69, 71, 73, 75, 85, 86, 99, 101, ...
This states these computed assertions: the reciprocal exists in Z[[x]], its first twelve coefficients are
as displayed, and for n <= 101 the coefficient of x^n is odd exactly when n is in the listed set (the
listed initial segment, which ends at 101). Coefficients are integers; the reciprocal is any R with
R * C = 1, which is unique.
-/

namespace OMA.S_mo_180597

open Classical in
/-- The series 1 + x + x^8 + x^27 + ... with integer coefficients. -/
noncomputable def C : PowerSeries ℤ := PowerSeries.mk fun n => if ∃ k : ℕ, k ^ 3 = n then 1 else 0

/-- The listed initial segment of the exponents with odd coefficient. -/
def S : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 16, 19, 20, 23, 29, 32, 34, 35, 37, 45, 47,
  48, 49, 53, 54, 57, 58, 67, 69, 71, 73, 75, 85, 86, 99, 101}

theorem main : (∃ R : PowerSeries ℤ, R * C = 1) ∧
    ∀ R : PowerSeries ℤ, R * C = 1 →
      ((List.range 12).map fun n => PowerSeries.coeff n R) = [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3] ∧
      ∀ n : ℕ, n ≤ 101 → (Odd (PowerSeries.coeff n R) ↔ n ∈ S) := by
  sorry

end OMA.S_mo_180597
