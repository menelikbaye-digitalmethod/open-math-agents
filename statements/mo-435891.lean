import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# The divergent sum $\sum_{n=1}^\infty (-1)^n (n^2)! x^n$

Source: https://mathoverflow.net/questions/435891
Credit: @yhay81

The question asks for a way to assign a value to the divergent series
`∑ (-1)^n (n^2)! x^n` that is "formally connected" to it through some equation. To explain
what it means, it gives two worked examples: the series `f(x) = ∑_{n ≥ 0} n! x^n` formally
solves `x d/dx (x f(x)) = f(x) - 1`, and `∑_{n ≥ 0} 2^{n^2} x^n` formally solves
`2x f(2^2 x) = f(x) - 1`.

Stated here: these two formal identities, in the ring `ℚ⟦X⟧` of formal power series, with
`d/dX` the formal derivative and `f(2^2 x)` the rescaled series `rescale 4 f`.

Not stated here: the question itself, a regularized value of `∑ (-1)^n (n^2)! x^n`, and the
analytic assignment through the exponential integral.
-/

namespace OMA.S_mo_435891

open PowerSeries

/-- Both worked examples of the question: `x (x f)' = f - 1` for `f = ∑ n! x^n`, and
`2x g(4x) = g - 1` for `g = ∑ 2^{n^2} x^n`. -/
theorem main :
    X * d⁄dX ℚ (X * PowerSeries.mk fun n => (n.factorial : ℚ)) =
        (PowerSeries.mk fun n => (n.factorial : ℚ)) - 1 ∧
      2 * X * rescale (4 : ℚ) (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2)) =
        (PowerSeries.mk fun n => (2 : ℚ) ^ (n ^ 2)) - 1 := by
  sorry

end OMA.S_mo_435891
