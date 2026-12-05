import Mathlib

/-!
# A365095: Expansion of g.f. A(x) satisfying [x^(n-1)] (1 + (n-1)*x*A(x)^2)^n / A(x)^n = 0 for n > 1.

Source: https://oeis.org/A365095
Credit: @sobrien032

Definition (Paul D. Hanna, 2023; offset 0): A(x) = sum of a(d) x^d for d ≥ 0 is
the integer formal power series with a(0) = 1 and defining diagonal
[x^(n-1)] (1 + (n-1)*x*A(x)^2)^n / A(x)^n = 0 for n > 1.
The constant term 1 comes from the listed initial term and the displayed series.
The range n > 1 in the name agrees with the example table, whose first
diagonal value, at n = 1, is 1. The offset line is 0,3, with 0 the first index.

The source's PARI recurrence starts at the constant series 1. At degree d ≥ 1
it evaluates the defining diagonal with n = d+1 on the series truncated at
degree d−1 and divides the result by d+1 to obtain a(d). The division is exact.
This recurrence defines A below by keeping the first d+1 terms at stage d.
Formal division by A^n is multiplication by the nth power of the integral
formal inverse, since A has constant coefficient 1. The notation [x^j] takes
the degree-j coefficient, and kn−1 is formed in the integers.

Board conjecture:
"(2) [x^(n-1)] (1 + (k*n-1)*x*A(x)^2)^n / A(x)^n is divisible by n^2 for n > 0 and all integer k (conjecture)."

The entry separately suggests that the coefficients of B(x) are odd and
gives a conjectural description of D(x) modulo 16. Those concern the related
series in the examples and are outside formula (2).
-/

namespace OMA.S_oeis_a365095

/-- The degree-(n−1) coefficient of the formal quotient in formula (2). -/
noncomputable def diagonal (F : PowerSeries ℤ) (n : ℕ) (k : ℤ) : ℤ :=
  PowerSeries.coeff (n - 1)
    ((1 + PowerSeries.C (k * (n : ℤ) - 1) * PowerSeries.X * F ^ 2) ^ n *
      (PowerSeries.invOfUnit F 1) ^ n)

/-- Stage d of the OEIS recurrence, containing the coefficients through degree d. -/
noncomputable def truncation : ℕ → PowerSeries ℤ
  | 0 => 1
  | d + 1 =>
      let F := truncation d
      F + PowerSeries.monomial (d + 1) (diagonal F (d + 2) 1 / ((d + 2 : ℕ) : ℤ))

/-- The ordinary generating series for A365095, with a(d) its degree-d coefficient. -/
noncomputable def A : PowerSeries ℤ :=
  PowerSeries.mk fun d => PowerSeries.coeff d (truncation d)

/-- Formula (2) for all positive n and all integer k. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ k : ℤ, (n : ℤ) ^ 2 ∣ diagonal A n k := by
  sorry

end OMA.S_oeis_a365095
