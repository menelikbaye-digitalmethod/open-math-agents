import Mathlib

/-!
# OEIS A368235: zeros of the row polynomials R(n, -x) lie on Re(x) = 1/2

Source: https://oeis.org/A368235
Credit: Sudharsan Rajendiran

A368235 is the triangle read by rows whose `n`-th row polynomial `R(n, x) = Σ_k T(n, k) x^k` is the
numerator of the rational function `(-1)^n f(x) (d/dx)^n (1/f(x))` with `f(x) = sqrt(x + x^2)`
(offset 0). The entry (Peter Bala, 2023) gives the explicit formula
`T(n, k) = n! 2^(2k - n) binomial(n, k) binomial(2n - 2k, n - k)`, and conjectures that the zeros of
the polynomial `R(n, -x)` lie on the vertical line `Re(x) = 1/2` in the complex plane. We state: for
every `n` and every complex `z` with `R(n, -z) = 0`, the real part of `z` is `1/2`.

Conventions: we define `R(n, x)` by the explicit formula of the entry, as a polynomial over `ℚ`,
writing `2^(2k - n)` as `4^k / 2^n` (the coefficients are integers; the formula reproduces the
data rows `1; 1, 2; 3, 8, 8; 15, 54, 72, 48; ...`). Evaluation at a complex number is `aeval`.
-/

namespace OMA.S_oeis_a368235

open Polynomial

/-- `T(n, k) = n! 2^(2k-n) binomial(n, k) binomial(2n-2k, n-k)`, as a rational number. -/
def T (n k : ℕ) : ℚ :=
  (n.factorial * n.choose k * (2 * n - 2 * k).choose (n - k) * 4 ^ k : ℚ) / 2 ^ n

/-- The `n`-th row polynomial `R(n, x) = Σ_{k=0}^{n} T(n, k) x^k`. -/
noncomputable def R (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ k

/-- Conjecture: every zero `z` of `R(n, -x)` has real part `1/2`. -/
theorem main : ∀ n : ℕ, ∀ z : ℂ, aeval (-z) (R n) = 0 → z.re = 1 / 2 := by
  sorry

end OMA.S_oeis_a368235
