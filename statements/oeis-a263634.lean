import Mathlib

/-!
# A263634: Kurkov's recurrence for the logarithmic polynomials

Source: https://oeis.org/A263634 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

Row `n` of A263634 lists the coefficients of the logarithmic polynomial `L_n(x_1, x_2, ...)`,
defined by `log(1 + Sum_{i>=1} x_i t^i / i!) = Sum_{n>=1} L_n t^n / n!` (Comtet, Eq. [5a]).
We work in `MvPolynomial ℕ ℚ` (variable `i` is `x_i`) and state the conjecture as an identity of
polynomials, independent of the order in which the row lists the monomials.

Conventions: with `F(t) = 1 + Sum_{i>=1} x_i t^i / i!`, the series `log F` has constant term `0`
and derivative `F'/F`, so `L_(n+1) = n! * [t^n] (F' * F⁻¹)`. Since `F` has constant term `1`, its
inverse is `PowerSeries.invOfUnit F 1`.

Conjecture (Mikhail Kurkov, Mar 30 2025; noted as true by Peter Luschny, Nov 27 2026):
the row polynomials are `R(n,1)` for `n > 0`, where `R(1,k) = x_k` for `k > 0` and
`R(n,k) = R(n-1,k+1) - Sum_{j=1..n-1} binomial(n-2,j-1) * R(j,k) * R(n-j,1)` for `n > 1`, `k > 0`.
`R(0,k)` lies outside the recurrence and is set to `0`.
-/

namespace OMA.S_oeis_a263634

open PowerSeries

/-- The exponential generating function `1 + Sum_{i>=1} x_i t^i / i!`. -/
noncomputable def F : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun i => if i = 0 then 1 else ((i.factorial : ℚ)⁻¹) • MvPolynomial.X i

/-- The logarithmic polynomial `L_(n+1)`, read off from `(log F)' = F' / F`. -/
noncomputable def L (n : ℕ) : MvPolynomial ℕ ℚ :=
  (n.factorial : ℚ) • coeff n (d⁄dX (MvPolynomial ℕ ℚ) F * F.invOfUnit 1)

/-- Kurkov's array `R(n,k)`. -/
noncomputable def R : ℕ → ℕ → MvPolynomial ℕ ℚ
  | 0, _ => 0
  | 1, k => MvPolynomial.X k
  | n + 2, k => R (n + 1) (k + 1) -
      ∑ j : Fin (n + 1), (n.choose j : ℚ) • (R (j + 1) k * R (n + 1 - j) 1)

/-- Kurkov's conjecture: `L_(n+1) = R(n+1,1)`. -/
theorem main : ∀ n : ℕ, L n = R (n + 1) 1 := by
  sorry

end OMA.S_oeis_a263634
