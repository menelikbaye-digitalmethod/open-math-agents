import Mathlib

/-!
# The transformed optimal stopping boundary

Matteo Basei, Giorgio Ferrari and Neofytos Rodosthenous,
*Uncertainty over Uncertainty in Environmental Policy Adoption: Bayesian Learning of
Unpredictable Socioeconomic Costs*, Lemma 4.10, with the expression in equation (4.28).
https://arxiv.org/abs/2304.10344

The original boundary is positive, nonincreasing and right-continuous by Corollary 4.8.
Its logarithmic change of coordinates gives a strictly increasing, right-continuous
inverse boundary on the interior probability interval.
-/

namespace OMA.S_arxiv_2304_10344

def probabilities : Set ℝ := Set.Ioo 0 1

noncomputable def transformedBoundary (σ α : ℝ) (b : ℝ → ℝ) (p : ℝ) : ℝ :=
  Real.log ((p / (1 - p)) ^ (σ ^ 2 / (2 * α)) / b p)

theorem main : ∀ (σ α : ℝ) (hσ : 0 < σ) (hα : 0 < α) (b : ℝ → ℝ)
    (hb_pos : ∀ p ∈ probabilities, 0 < b p)
    (hb_mono : AntitoneOn b probabilities)
    (hb_right : ∀ p ∈ probabilities, ContinuousWithinAt b (probabilities ∩ Set.Ici p) p),
    StrictMonoOn (transformedBoundary σ α b) probabilities ∧
      ∀ p ∈ probabilities,
        ContinuousWithinAt (transformedBoundary σ α b) (probabilities ∩ Set.Ici p) p := by
  sorry

end OMA.S_arxiv_2304_10344
