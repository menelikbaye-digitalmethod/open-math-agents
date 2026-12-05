import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Degree of parametrization of `SO_n`?

Source: https://mathoverflow.net/questions/403787
Credit: @yhay81

The question asks for the asymptotics of the degree of `SO_n` (and related groups) as affine
varieties, and how small the degree of a surjective morphism `𝔸^M → G` can be. A comment on the
question points out that the second question cannot be answered as written, because there is no
non-constant morphism from `𝔸^n` to
`SO(2) = {[[x, y], [-y, x]] : x^2 + y^2 = 1}`: with `√-1` in `K`, `(x + √-1 y)(x - √-1 y) = 1`
on `SO(2)`, so `x + √-1 y` pulls back to a unit of `K[t_1, ..., t_n]`, and there are no
nonconstant units there (otherwise base change to `K[√-1]`).

That observation is stated here for `K = ℂ` and `K = ℝ`. A morphism `𝔸^n → SO(2)` is given by
two polynomials `p, q ∈ K[t_1, ..., t_n]` (the entries `x` and `y`) with `p^2 + q^2 = 1`; the
claim is that every such pair is constant: `p = C (p.coeff 0)` and `q = C (q.coeff 0)`.

Not stated here: the asymptotics of `deg SO_n`, the minimal degree of a surjective
parametrization of `SO_n` for larger `n`, and the case of other fields.
-/

namespace OMA.S_mo_403787

/-- Every polynomial map `𝔸^n → SO(2)` over `ℂ` and over `ℝ` is constant. -/
theorem main :
    (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) ∧
      (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℝ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) := by
  sorry

end OMA.S_mo_403787
