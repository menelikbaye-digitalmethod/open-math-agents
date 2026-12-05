import Mathlib

/-!
# Nonconstant smooth maps into linear isometries from $\mathbb{R}^4$ to $\mathbb{R}^5$

Source: https://mathoverflow.net/questions/364499 (SubGeo, 2020-06-30; CC BY-SA).
Credit: @Toolbloxindex

Does there exist a nonconstant smooth map $f:\mathbb{R}^4\setminus\{0\}\to L\left(\mathbb{R}^4,\mathbb{R}^5\right)$ such that each $f(x):\mathbb{R}^4\to\mathbb{R}^5$ is an isometric linear map and $x\in\bigcap_{i=1}^4\ker\frac{\partial f}{\partial x_i}(x)$ for all $x\in\mathbb{R}^4\setminus\{0\}$?

Conventions: The source and target vector spaces are `EuclideanSpace ℝ (Fin 4)` and
`EuclideanSpace ℝ (Fin 5)` with their Euclidean norms. The map-valued codomain is the space
of continuous real linear maps, with its operator norm. We use an ambient representative
and restrict every condition to the complement of the origin. Nonconstancy means that
its values at two points of that complement differ. Smoothness is `ContDiffOn ℝ ∞`, and
pointwise distance preservation is `Isometry` on the underlying function of the linear map.
The partial derivatives are `fderivWithin` applied to the standard coordinate vectors
`EuclideanSpace.single i 1` for `i : Fin 4`, which numbers the four coordinates from
zero in Lean. Kernel membership requires each resulting linear map to send the point to zero.

Not stated here: The example with target dimension eight, the claims about isometric
immersions of spheres, and the question about an analytical proof discussed in the comments.
-/

namespace OMA.S_mo_364499

open scoped ContDiff

/-- The four-dimensional real Euclidean space in the question. -/
abbrev Domain := EuclideanSpace ℝ (Fin 4)

/-- The five-dimensional real Euclidean space in the question. -/
abbrev Codomain := EuclideanSpace ℝ (Fin 5)

/-- The domain of the smooth map, obtained by removing the origin. -/
def puncturedDomain : Set Domain := ({0} : Set Domain)ᶜ

theorem main :
    ∃ f : Domain → (Domain →L[ℝ] Codomain),
      (∃ x ∈ puncturedDomain, ∃ y ∈ puncturedDomain, f x ≠ f y) ∧
      ContDiffOn ℝ ∞ f puncturedDomain ∧
      (∀ x ∈ puncturedDomain,
        Isometry (f x) ∧
        (∀ i : Fin 4, (fderivWithin ℝ f puncturedDomain x (EuclideanSpace.single i 1)) x = 0)) := by
  sorry

end OMA.S_mo_364499
