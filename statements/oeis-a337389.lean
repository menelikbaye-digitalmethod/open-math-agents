import Mathlib

/-!
# A337389: Bala's conjecture on the columns of the square array

Source: https://oeis.org/A337389 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

The square array `T(n,k)`, `n, k >= 0`, has column `k` equal to the expansion of
`sqrt((1+(k-4)*x+sqrt(1-2*(k+4)*x+((k-4)*x)^2)) / (2*(1-2*(k+4)*x+((k-4)*x)^2)))`.
We use the explicit formula for the entries given in the entry:
`T(n,k) = Sum_{j=0..n} k^(n-j) * binomial(2*j,j) * binomial(2*n,2*j)`.

Conjecture (Peter Bala, May 03 2022; checked there only for k = 0 and k = 4):
for every `k >= 0`, `T(n,k) = [x^n] ((1 + (k-2)*x + x^2) * (1 + x)^2 / (1 - x)^2)^n`.
We work in `PowerSeries ℚ`, where `(1 - x)^2` is inverted with `⁻¹`.
-/

namespace OMA.S_oeis_a337389

open PowerSeries

/-- `T(n,k) = Sum_{j=0..n} k^(n-j) * binomial(2*j,j) * binomial(2*n,2*j)`. -/
def T (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), k ^ (n - j) * (2 * j).choose j * (2 * n).choose (2 * j)

/-- `(1 + (k-2)*x + x^2) * (1 + x)^2 / (1 - x)^2`. -/
noncomputable def F (k : ℕ) : PowerSeries ℚ :=
  (1 + C ((k : ℚ) - 2) * X + X ^ 2) * (1 + X) ^ 2 * ((1 - X) ^ 2)⁻¹

theorem main : ∀ n k : ℕ, (T n k : ℚ) = coeff n (F k ^ n) := by
  sorry

end OMA.S_oeis_a337389
