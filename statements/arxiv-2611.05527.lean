import Mathlib

/-!
# Bregman divergence under convex and affine additions

Cedar Site Bai, *Tight Lower Bounds under Matched High-Order Hölder Smoothness and
Uniform Convexity*, Lemma B.20.
https://arxiv.org/abs/2611.05527

Adding an affine function contributes zero Bregman divergence. A differentiable
convex addition contributes a nonnegative divergence, preserving every lower bound
for the original divergence.
-/

namespace OMA.S_arxiv_2611_05527

noncomputable def divergence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (y x : E) : ℝ :=
  f y - f x - fderiv ℝ f x (y - x)

theorem main : ∀ (d : ℕ) (F G : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ),
    Differentiable ℝ F → Differentiable ℝ G → ConvexOn ℝ Set.univ G →
    ∀ x y,
      let H := fun z => F z + G z + (L z + c)
      divergence H y x = divergence F y x + divergence G y x ∧
        divergence F y x ≤ divergence H y x := by
  sorry

end OMA.S_arxiv_2611_05527
