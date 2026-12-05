import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Joint law from two marginals and the law of the spread

MathOverflow 14658, https://mathoverflow.net/questions/14658

The jointly Gaussian case: the laws of the two coordinates and of their
difference uniquely determine the joint law. More generally the third law
may be that of any linear combination with both coefficients nonzero.
-/

namespace OMA.S_mo_14658

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (μ ν : Measure (ℝ × ℝ)) [IsGaussian μ] [IsGaussian ν] (a b : ℝ),
      a ≠ 0 → b ≠ 0 →
      μ.map Prod.fst = ν.map Prod.fst →
      μ.map Prod.snd = ν.map Prod.snd →
      μ.map (fun p ↦ a * p.1 + b * p.2) = ν.map (fun p ↦ a * p.1 + b * p.2) →
      μ = ν := by
  sorry

end OMA.S_mo_14658
