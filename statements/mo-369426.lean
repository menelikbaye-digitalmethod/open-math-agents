import Mathlib
/-!
# Analytic p-adic functions that take an algebraic value
Source: https://mathoverflow.net/questions/369426
Credit: @Aryan-Poonacha
Does it exist $\alpha\in\overline{\mathbb Q}\cap f(\mathcal D)$?
Yes. I read the question, Will Sawin's answer (2020-08-18), and the
displayed thread on 2026-11-29 UTC. There was no accepted answer. Sawin
gave the affirmative answer using local inversion; only the Lean
formalization of that result is this submission's own. The second ask
about inputs in the p-adic rationals is omitted.

The ball of radius p^(−r) describes the strict valuation cut. On a
one-dimensional field, multilinear power series are scalar power series.
-/
namespace OMA.S_mo_369426

theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (r : ℝ) (f : PadicComplex p → PadicComplex p)
    (a : FormalMultilinearSeries (PadicComplex p) (PadicComplex p) (PadicComplex p)),
    HasFPowerSeriesOnBall f a 0 (ENNReal.ofReal ((p : ℝ) ^ (-r))) →
    let D := Metric.ball (0 : PadicComplex p) ((p : ℝ) ^ (-r))
    (∃ x ∈ D, ∃ y ∈ D, f x ≠ f y) →
      ∃ z ∈ D, IsAlgebraic ℚ (f z) := by
  sorry

end OMA.S_mo_369426
