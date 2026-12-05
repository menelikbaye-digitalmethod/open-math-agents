import Mathlib

/-!
# The centered Gaussian exponential moment bound

Alisa Kirichenko and Peter Grünwald, *Minimax rates without the fixed sample size assumption*,
Proposition 5.2(i).
https://arxiv.org/abs/2006.11170

The unit-variance Gaussian location family satisfies Assumption 2 with variance proxy one
and any positive cutoff. The centered exponential moment equals the bound for every real tilt.
-/

namespace OMA.S_arxiv_2006_11170

open ProbabilityTheory MeasureTheory

theorem main :
    ∀ (δ : ℝ) (hδ : 0 < δ) (μ η : ℝ) (hη : |η| ≤ δ),
      (∫ x, Real.exp (η * (x - μ)) ∂gaussianReal μ 1) ≤ Real.exp (η ^ 2 / 2) := by
  sorry

end OMA.S_arxiv_2006_11170
