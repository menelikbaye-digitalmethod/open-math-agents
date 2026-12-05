import Mathlib

/-!
# The Dirichlet series of the sum-of-divisors function

Source: https://mathoverflow.net/questions/468427
Credit: @zarnab222-dev

The question studies the number-of-sublattices function f_n, defined by
zeta(s) zeta(s-1) ... zeta(s-n+1) = sum of f_n(m)/m^s, and uses its case n = 2: Since
zeta(s) zeta(s - 1) = sum over m >= 1 of sigma_1(m)/m^s ... This file states that identity of
Dirichlet series, for every complex s with real part > 2 (where both sides converge
absolutely), with sigma_1(m) the sum of the divisors of m (Mathlib's `ArithmeticFunction.sigma 1`)
and the Riemann zeta function `riemannZeta`. The m = 0 term of the sum is 0. The question about
the error term is not addressed.
-/

namespace OMA.S_mo_468427

theorem main : ∀ s : ℂ, 2 < s.re →
    riemannZeta s * riemannZeta (s - 1) =
      ∑' m : ℕ, ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) / (m : ℂ) ^ s := by
  sorry

end OMA.S_mo_468427
