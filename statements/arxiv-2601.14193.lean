import Mathlib

/-!
# Uniform boundedness of complex measures

Jakob Schuhmacher and Thomas Wannerer, *Translation invariant curvature measures of convex bodies*,
Lemma 4.2.
https://arxiv.org/abs/2601.14193

On a locally compact Hausdorff space, a family of finite complex Radon measures
with bounded integrals against each test function in C₀ has bounded total
variation norms. We use the isometric Riesz representation described in §4:
a measure is represented by its integration functional on C₀, and its total
variation norm is the operator norm.
-/

namespace OMA.S_arxiv_2601_14193

open scoped ZeroAtInfty

theorem main : ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (M : Set (C₀(X, ℂ) →L[ℂ] ℂ))
    (h : ∀ f : C₀(X, ℂ), ∃ C : ℝ, ∀ μ ∈ M, ‖μ f‖ ≤ C),
    ∃ C : ℝ, ∀ μ ∈ M, ‖μ‖ ≤ C := by
  sorry

end OMA.S_arxiv_2601_14193
