import Mathlib

/-!
# A119370: G.f. satisfies A(x) = 1 + x*A(x)^2 + x^2*(A(x)^2 - A(x)).

Source: https://oeis.org/A119370
Credit: @Squee451

Data (offset 0): 1, 1, 2, 6, 19, 64, 225, 816, 3031, 11473, 44096, 171631, 675130, 2679728, ...

Conjecture (Peter Bala, Sep 10 2024, in the entry's formula section):
A(x) = 1 + x*exp(Sum_{n >= 1} g(n, x)*x^n/n), where g(n, x) = Sum_{k = 0..n} binomial(n, k)^2*(1 + x)^k.

Conventions.
* Formal power series over ℚ. `g n` is the polynomial `∑_{k=0}^{n} binomial(n,k)^2 (1+x)^k`.
* `L = ∑_{n ≥ 1} g(n, x) x^n / n` is given by its coefficients: the coefficient of `x^m` is the
  finite sum over `1 ≤ n ≤ m` of `(coefficient of x^(m-n) in g n) / n`. Its constant term is 0,
  and `exp(L)` is the substitution of `L` into the exponential series (`PowerSeries.exp`).
* The functional equation determines `A` (its constant term is forced to be 1 and each further
  coefficient is determined by the earlier ones); the statement is made for every power series
  satisfying it.
-/

namespace OMA.S_oeis_a119370

open PowerSeries

/-- `g(n, x) = ∑_{k=0}^{n} binomial(n,k)^2 * (1+x)^k`. -/
noncomputable def g (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((n.choose k : ℚ) ^ 2) * (1 + Polynomial.X) ^ k

/-- `L = ∑_{n ≥ 1} g(n, x) * x^n / n`. -/
noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ n ∈ Finset.Icc 1 m, (g n).coeff (m - n) / (n : ℚ)

theorem main : ∀ A : PowerSeries ℚ,
    A = 1 + X * A ^ 2 + X ^ 2 * (A ^ 2 - A) →
    A = 1 + X * PowerSeries.subst L (PowerSeries.exp ℚ) := by
  sorry

end OMA.S_oeis_a119370
