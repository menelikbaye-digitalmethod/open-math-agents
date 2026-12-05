import Mathlib

/-!
# OEIS A275052: G.f. 3F2([1/7, 2/7, 4/7], [1/2, 1], 2401 x)

Source: https://oeis.org/A275052
Credit: @rantech-za

A275052(n), offset 0, is the coefficient of `x^n` in the hypergeometric series
`3F2([1/7, 2/7, 4/7], [1/2, 1], 2401 x)`, i.e.
`a(n) = 2401^n (1/7)_n (2/7)_n (4/7)_n / ((1/2)_n n!^2)` with `(c)_n` the rising factorial.
The entry lists this series among the other hypergeometric blind spots for Christol's conjecture
(Bostan link, arXiv:1211.6031): it is a globally bounded D-finite series (integer coefficients,
D-finite with a first-order recurrence), and Christol's conjecture predicts that every such series
is the diagonal of a rational function. For this series that is not known: Bostan-Yurkevich
(arXiv:2008.12809, footnote 7) list `3F2([1/7, 2/7, 4/7], [1, 1/2], t)` among the three cases of
arXiv:1211.6031 still unsolved, and Rivoal-Roques show it has infinite Hadamard grade assuming the
Rohrlich-Lang conjecture. Scaling `x` by a nonzero constant does not change whether a series is a
diagonal. We state the predicted claim: there are `d` and polynomials `P, Q` in `d` variables over
`ℚ`, with `Q(0) ≠ 0`, such that `a(n)` is the coefficient of `(x_1 ... x_d)^n` in the expansion of
`P/Q`.

Conventions: `a` is `ℚ`-valued, defined by the Pochhammer product (`ascPochhammer ℚ n` evaluated
at the parameter); the rational function is `P * Q⁻¹` in `MvPowerSeries (Fin d) ℚ` (the inverse
exists since the constant coefficient of `Q` is nonzero); the monomial `(x_1 ... x_d)^n` is the
exponent vector `Finsupp.equivFunOnFinite.symm fun _ => n`.
-/

namespace OMA.S_oeis_a275052

/-- A275052(n) = `2401^n (1/7)_n (2/7)_n (4/7)_n / ((1/2)_n n!^2)`, the `n`-th coefficient of
`3F2([1/7, 2/7, 4/7], [1/2, 1], 2401 x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  2401 ^ n * (ascPochhammer ℚ n).eval (1 / 7 : ℚ) * (ascPochhammer ℚ n).eval (2 / 7 : ℚ) *
    (ascPochhammer ℚ n).eval (4 / 7 : ℚ) /
    ((ascPochhammer ℚ n).eval (1 / 2 : ℚ) * (n.factorial : ℚ) ^ 2)

/-- The predicted claim of Christol's conjecture for A275052: its g.f. is the diagonal of a rational
function with rational coefficients. -/
theorem main :
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) = a n := by
  sorry

end OMA.S_oeis_a275052
