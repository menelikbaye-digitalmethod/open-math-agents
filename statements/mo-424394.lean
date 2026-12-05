import Mathlib

/-!
# Permutahedra Euler characteristic polynomials from cumulant-moment relation, a combinatorial proof?

Source: https://mathoverflow.net/questions/424394
Credit: @zarnab222-dev

For the e.g.f. f(x) = 1 + sum_(n >= 1) m_n x^n / n!, the cumulants c_n are defined by
sum_(n >= 1) c_n x^n / n! = ln f(x), and the source states: It is straightforward to show
analytically that d c_n / d m_k = binom(n, k) p_(n-k), where p_n are the refined Euler
characteristic partition polynomials of the permutohedra (the b_n of OEIS A133314, the e.g.f.
coefficients of 1 / f(x)), with the binomial coefficient vanishing for k > n.
This states that identity for all n and all k >= 1.
Conventions: the moments m_1, m_2, ... are the variables of the rational polynomial ring
MvPolynomial N Q (m_k is the variable X k, and m_0 = 1); ln f is Mathlib's logOf f, the series
log(1 + X) substituted at f - 1; 1 / f is invOfUnit f 1 (f has constant term 1); c_n and p_n are
n! times the n-th coefficients; the derivative is MvPolynomial.pderiv k.
-/

namespace OMA.S_mo_424394

/-- Polynomials in the moments `m_1, m_2, ...` (the variable `MvPolynomial.X k` is `m_k`). -/
abbrev R := MvPolynomial ℕ ℚ

/-- The moment `m_n`, with `m_0 = 1`. -/
noncomputable def mom (n : ℕ) : R := if n = 0 then 1 else MvPolynomial.X n

/-- The e.g.f. `f(x) = 1 + sum m_n x^n / n!`. -/
noncomputable def f : PowerSeries R :=
  PowerSeries.mk fun n => MvPolynomial.C (1 / (n.factorial : ℚ)) * mom n

/-- The cumulant `c_n`: `n!` times the `n`-th coefficient of `ln f`. -/
noncomputable def cum (n : ℕ) : R := (n.factorial : R) * PowerSeries.coeff n (PowerSeries.logOf f)

/-- `p_n`: `n!` times the `n`-th coefficient of `1 / f`. -/
noncomputable def p (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.invOfUnit f 1)

theorem main : ∀ n k : ℕ, 1 ≤ k →
    MvPolynomial.pderiv k (cum n) = (n.choose k : R) * p (n - k) := by
  sorry

end OMA.S_mo_424394
