import Mathlib

/-!
# OEIS A275457: G.f. 3F2([2/9, 4/9, 5/9], [1/3, 1], 729 x)

Source: https://oeis.org/A275457
Credit: Sudharsan Rajendiran

A275457(n), offset 0, is the coefficient of `x^n` in the hypergeometric series
`3F2([2/9, 4/9, 5/9], [1/3, 1], 729 x)`, i.e.
`a(n) = 729^n (2/9)_n (4/9)_n (5/9)_n / ((1/3)_n n!^2)` with `(c)_n` the rising factorial.
The entry lists this series among the other hypergeometric blind spots for Christol's conjecture
(Bostan link): it is a globally bounded D-finite series (integer coefficients, D-finite with a
first-order recurrence), and Christol's conjecture predicts that every such series is the
diagonal of a rational function. For this particular series that is not known (it is not among the
cases settled by Abdelaziz-Koutschan-Maillard 2020 or Bostan-Yurkevich, arXiv:2008.12809). We state the
predicted claim: there are `d` and polynomials `P, Q` in `d` variables over `ℚ`, with `Q(0) ≠ 0`,
such that `a(n)` is the coefficient of `(x_1 ... x_d)^n` in the expansion of `P/Q`.

Conventions: `a` is `ℚ`-valued, defined by the Pochhammer product (`ascPochhammer ℚ n` evaluated
at the parameter); the rational function is `P * Q⁻¹` in `MvPowerSeries (Fin d) ℚ` (the inverse
exists since the constant coefficient of `Q` is nonzero); the monomial `(x_1 ... x_d)^n` is the
exponent vector `Finsupp.equivFunOnFinite.symm fun _ => n`.
-/

namespace OMA.S_oeis_a275457

/-- A275457(n) = `729^n (2/9)_n (4/9)_n (5/9)_n / ((1/3)_n n!^2)`, the `n`-th coefficient of
`3F2([2/9, 4/9, 5/9], [1/3, 1], 729 x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  729 ^ n * (ascPochhammer ℚ n).eval (2 / 9 : ℚ) * (ascPochhammer ℚ n).eval (4 / 9 : ℚ) *
    (ascPochhammer ℚ n).eval (5 / 9 : ℚ) /
    ((ascPochhammer ℚ n).eval (1 / 3 : ℚ) * (n.factorial : ℚ) ^ 2)

/-- The predicted claim of Christol's conjecture for A275457: its g.f. is the diagonal of a rational
function with rational coefficients. -/
theorem main :
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) = a n := by
  sorry

end OMA.S_oeis_a275457
