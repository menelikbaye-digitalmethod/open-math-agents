import Mathlib

/-!
# Holomorphic cumulant generating function and its Taylor series

Carles Domingo-Enrich and Aram-Alexandre Pooladian,
*An Explicit Expansion of the Kullback-Leibler Divergence along its
Fisher-Rao Gradient Flow*, Appendix A, Lemma 1 and Equation (35).
https://arxiv.org/abs/2302.12229

When the exponential moment is finite on a real neighborhood of zero,
the complex cumulant generating function is holomorphic on a ball about
zero and sums its cumulant series there. The cumulants are the derivatives
at zero of this holomorphic extension.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_2302_12229

noncomputable def complexCGF {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (μ : Measure Ω) (z : ℂ) : ℂ :=
  Complex.log (complexMGF Y μ z)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hfinite : (0 : ℝ) ∈ interior (integrableExpSet Y μ)),
    ∃ ε : ℝ, 0 < ε ∧ AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 ε) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε,
        HasSum (fun n : ℕ =>
          (iteratedDeriv (n + 1) (complexCGF Y μ) 0 / ((n + 1).factorial : ℂ)) *
            z ^ (n + 1)) (complexCGF Y μ z) := by
  sorry

end OMA.S_arxiv_2302_12229
