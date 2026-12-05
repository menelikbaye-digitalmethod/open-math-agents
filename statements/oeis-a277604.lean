import Mathlib

/-!
# A277604: even-indexed coefficients of `A(k,x) = sqrt(1 + 2xA + (4k+1)x^2 A^2)`

Source: https://oeis.org/A277604 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

For `k >= 0`, `A(k,x)` is the formal power series with constant term `1` that satisfies
`A(k,x) = sqrt(1 + 2*x*A(k,x) + (4*k+1)*x^2*A(k,x)^2)`, and `T(k,n) = [x^n] A(k,x)`.
We state "the square root with constant term `1`" as `A^2 = 1 + 2*x*A + (4*k+1)*x^2*A^2` with
`constantCoeff A = 1`. The first conjunct says such a series exists; the second is the conjecture,
stated for every such series.

A046521 is the triangle `T(n,m) = binomial(2*n,n) * binomial(n,m) / binomial(2*m,m)` for
`0 <= m <= n` (the array `binomial(-1/2-i,j) * (-4)^j` read as a triangle; this is the
formula given in A046521).

Conjecture (Werner Schulte, Aug 02 2017): `T(k,2*n) = Sum_{i=0..n} A046521(n,i) * k^(n-i)`
for `k, n >= 0`.
-/

namespace OMA.S_oeis_a277604

open PowerSeries

/-- The triangle A046521. -/
noncomputable def a046521 (n m : ℕ) : ℚ :=
  ((2 * n).choose n * n.choose m : ℚ) / (2 * m).choose m

/-- The defining equation of `A(k,x)` (with constant term `1`). -/
def IsA (k : ℕ) (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧ A ^ 2 = 1 + 2 * X * A + (4 * k + 1 : ℚ) • (X ^ 2 * A ^ 2)

theorem main :
    (∀ k : ℕ, ∃ A : PowerSeries ℚ, IsA k A) ∧
    (∀ k : ℕ, ∀ A : PowerSeries ℚ, IsA k A → ∀ n : ℕ,
      coeff (2 * n) A = ∑ i ∈ Finset.range (n + 1), a046521 n i * (k : ℚ) ^ (n - i)) := by
  sorry

end OMA.S_oeis_a277604
