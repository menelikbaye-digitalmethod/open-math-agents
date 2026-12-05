import Mathlib

/-!
# Closed form expression for the following Polynomial

Source: https://mathoverflow.net/questions/487937
Credit: @marcusbuffett

The polynomials are defined by rho_0 = 1 and
rho_(i+1)(z) = rho_0(z) + sum_(j=0)^i (j+1) z rho_(i-j)(z).
The question asks for a closed (non-recursive) expression for their coefficients.
We state the closed form: the coefficient of z^k in rho_n is the binomial
coefficient C(n+k, 2k) (for k > n this is 0).
-/

namespace OMA.S_mo_487937

open Polynomial

/-- The recursively defined polynomials of the question. -/
noncomputable def rho : ℕ → Polynomial ℤ
  | 0 => 1
  | i + 1 => 1 + ∑ j : Fin (i + 1), C (((j : ℕ) : ℤ) + 1) * X * rho (i - j)
decreasing_by omega

/-- Closed form: the coefficient of `z ^ k` in `rho n` is `(n + k).choose (2 * k)`. -/
theorem main : ∀ n k : ℕ, (rho n).coeff k = ((n + k).choose (2 * k) : ℤ) := by
  sorry

end OMA.S_mo_487937
