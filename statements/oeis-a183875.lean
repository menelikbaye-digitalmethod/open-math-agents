import Mathlib

/-!
# A183875: `T(n,1) = A156017(n-1)`

Source: https://oeis.org/A183875 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A183875 is the triangle `T(n,k)` (`1 ≤ k ≤ n`) of the coefficients of `A(x)^k = Sum_{n>=k} T(n,k) x^n`,
where `A(x) = x + 4*x^2 + 24*x^3 + ...` satisfies `A = x*(a + b*A)/(c - d*A)` with `a = 1, b = 2, c = 1, d = 2`
(the name writes `A(x) = (a+b*x*A(x))/(c-d*x*A(x))`; the data `1, 4, 1, 24, 8, 1, ...` with `T(1,1) = 1` fix the
reading with the factor `x`). Data: `1, 4, 1, 24, 8, 1, 176, 64, 12, 1, 1440, 544, 120, 16, 1, ...`.
The entry gives the explicit (Lagrange inversion) formula, which we use as the definition:
`T(n,k) = k/n * 2^(n-k) * Sum_{i=0..n-k} binomial(n, n-k-i) * binomial(i+n-1, n-1)` for `n > 0`.

A156017 (Schroeder paths with two rise colors and two level colors, data `1, 4, 24, 176, 1440, ...`)
is given by the entry's formula `a(n) = 2^n * Sum_{k=0..n} C(n+k,2k) * A000108(k) = 2^n * A006318(n)`.

Conjecture (R. J. Mathar, Nov 14 2011): `T(n,1) = A156017(n-1)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a183875

/-- The triangle A183875 by its explicit formula (for `n > 0`). -/
noncomputable def T (n k : ℕ) : ℚ :=
  (k : ℚ) / n * 2 ^ (n - k) *
    ∑ i ∈ Finset.range (n - k + 1), ((n.choose (n - k - i) * (i + n - 1).choose (n - 1) : ℕ) : ℚ)

/-- A156017: `a(n) = 2^n * Sum_{k=0..n} C(n+k,2k) * Catalan(k)`. -/
def A156017 (n : ℕ) : ℕ :=
  2 ^ n * ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k

/-- Mathar's conjecture: `T(n,1) = A156017(n-1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n 1 = (A156017 (n - 1) : ℚ) := by
  sorry

end OMA.S_oeis_a183875
