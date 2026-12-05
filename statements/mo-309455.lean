import Mathlib

/-!
# MathOverflow 309455: Energy in doubling measure metric spaces

Source: https://mathoverflow.net/questions/309455
Credit: @YevhenDiachenko0

Let `(X, μ, d)` be a metric measure space with `μ` a doubling measure. For a relatively compact
set `U ⊆ X` put `I(U, μ, d) = ∫_U ∫_U log^2 (d(x,y)) dμ(x) dμ(y)`. The question asks whether there
are examples of such spaces with a relatively compact subset for which `I` is not finite.

We state the existence of an example. Conventions: `μ` is a Borel measure on a metric space `X`;
doubling means that every open ball of positive radius has positive finite measure and that
`μ (ball x (2 r)) ≤ C * μ (ball x r)` for all `x`, `r` with one finite constant `C`; `U` is
relatively compact when its closure is compact; `I` is the iterated lower Lebesgue integral of
the non-negative function `log^2 (d(x,y))`, and not finite means it equals `⊤`.
Note that `Real.log 0 = 0` in Mathlib, so the diagonal `x = y` contributes nothing to the formal
integral; this only makes the statement stronger than with the convention `log 0 = -∞`
(for which any atom of `μ` would make `I` infinite at once).
-/

namespace OMA.S_mo_309455

theorem main : ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (μ : MeasureTheory.Measure X),
    (∀ (x : X) (r : ℝ), 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
    (∃ C : NNReal, ∀ (x : X) (r : ℝ), μ (Metric.ball x (2 * r)) ≤ C * μ (Metric.ball x r)) ∧
    ∃ U : Set X, IsCompact (closure U) ∧
      ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (Real.log (dist x y) ^ 2) ∂μ ∂μ = ⊤ := by
  sorry

end OMA.S_mo_309455
