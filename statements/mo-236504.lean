import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Measuring similarity between curves or varieties

Source: https://mathoverflow.net/questions/236504 (2016).
Credit: @yhay81

The question asks how to tell which shapes real algebraic curves `P(x, y) = 0` can have, and
how to measure when two curves look alike. In passing it states: due to the transcendence of
`cos x`, no polynomial `P(x, y) ∈ ℝ[x, y]` has zero set equal to the graph of `y = cos x`.

Stated here: that remark, together with the stronger form it rests on. A real polynomial in two
variables (`MvPolynomial (Fin 2) ℝ`, evaluated at `![x, y]`) that vanishes on the whole graph
`{(x, cos x)}` is the zero polynomial; consequently no such polynomial has the graph as its
zero set.

Not stated here: the question's search for a measure of similarity between curves, its
conjecture about compact components (which it says is false), and the Bezout remark in a
comment.
-/

namespace OMA.S_mo_236504

/-- A real polynomial in `x, y` vanishing on the graph of `cos` is zero, so no real algebraic
curve is exactly the graph of `y = cos x`. -/
theorem main :
    (∀ P : MvPolynomial (Fin 2) ℝ, (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) →
        P = 0) ∧
      ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
        ∀ x y : ℝ, MvPolynomial.eval ![x, y] P = 0 ↔ y = Real.cos x := by
  sorry

end OMA.S_mo_236504
