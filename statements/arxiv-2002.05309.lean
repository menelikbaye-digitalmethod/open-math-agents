import Mathlib

/-!
# The duality gap controls distances to the crossed best responses

Yan Yan, Yi Xu, Qihang Lin, Wei Liu and Tianbao Yang,
*Optimal Epoch Stochastic Gradient Descent Ascent Methods for Min-Max Optimization*,
Lemma 1, equation (2).
https://arxiv.org/abs/2002.05309

For a strongly convex-concave objective with a saddle point, the sum of the
duality gaps at two feasible pairs bounds the weighted squared distances
from the first pair to the best responses of the second. The extrema in the
duality gaps are represented by their attained values.
-/

namespace OMA.S_arxiv_2002_05309

theorem main : ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set E} {Y : Set F}
    (f : E → F → ℝ) (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam)
    (hconv : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ f x y))
    (hconc : ∀ x ∈ X, StrongConcaveOn Y lam (f x))
    {xs x₀ x₁ u₀ u₁ : E} {ys y₀ y₁ v₀ v₁ : F}
    (hxs : xs ∈ X) (hys : ys ∈ Y)
    (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X) (hy₀ : y₀ ∈ Y) (hy₁ : y₁ ∈ Y)
    (hu₀ : u₀ ∈ X) (hu₁ : u₁ ∈ X) (hv₀ : v₀ ∈ Y) (hv₁ : v₁ ∈ Y)
    (hsx : ∀ x ∈ X, f xs ys ≤ f x ys)
    (hsy : ∀ y ∈ Y, f xs y ≤ f xs ys)
    (hmin₀ : ∀ x ∈ X, f u₀ y₀ ≤ f x y₀)
    (hmin₁ : ∀ x ∈ X, f u₁ y₁ ≤ f x y₁)
    (hmax₀ : ∀ y ∈ Y, f x₀ y ≤ f x₀ v₀)
    (hmax₁ : ∀ y ∈ Y, f x₁ y ≤ f x₁ v₁),
    μ / 4 * ‖u₁ - x₀‖ ^ 2 + lam / 4 * ‖v₁ - y₀‖ ^ 2 ≤
      (f x₀ v₀ - f u₀ y₀) + (f x₁ v₁ - f u₁ y₁) := by
  sorry

end OMA.S_arxiv_2002_05309
