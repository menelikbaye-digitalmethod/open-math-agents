import Mathlib

/-!
# An Alexandrov–Fenchel type inequality for sets with exterior tangent balls

Source: https://mathoverflow.net/questions/221591

Question: if `E ⊆ ℝⁿ` is convex with `|E| = |B₁|`, the Alexandrov–Fenchel inequalities give
`∫_{∂E} H ≥ ∫_{∂B₁} H`, where `H` is the mean curvature, normalized so that `H = n - 1` on the
unit sphere `∂B₁`. Suppose instead that every boundary point of `E` has an exterior tangent ball
of radius `r`. Does the candidate inequality
`∫_{∂E} (H + (n - 1) / r) ≥ ∫_{∂B₁} (H + (n - 1) / r)` hold? `main` states that it does.

Conventions:
* `E = {φ < 0}` is a bounded open set whose boundary is the regular zero set `∂E = φ⁻¹(0)` of a
  smooth function `φ : ℝⁿ → ℝ` (`dφ ≠ 0` on `φ⁻¹(0)`), so that the mean curvature of `∂E` is
  defined. Every bounded open set with smooth boundary arises this way.
* The mean curvature is the sum of the principal curvatures for the outer unit normal
  `∇φ / |∇φ|`, that is `H = div (∇φ / |∇φ|) = (|∇φ|² Δφ - ∇²φ(∇φ, ∇φ)) / |∇φ|³`; it equals
  `n - 1` on the unit sphere.
* `E` has an exterior tangent ball of radius `r` at `p ∈ ∂E` if some open ball of radius `r` is
  disjoint from `E` and has `p` on its boundary sphere.
* Surface integrals are taken for the `(n - 1)`-dimensional Hausdorff measure `μH[n - 1]`, whose
  normalization differs from surface measure by a positive factor depending only on `n`; the
  factor is common to both sides. The right-hand side is the integral of the constant
  `(n - 1) + (n - 1) / r` over the unit sphere, written as that constant times its measure.
* `n ≥ 2`, so that `∂E` is a hypersurface with a mean curvature.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_221591

open scoped ContDiff
open MeasureTheory

/-- The mean curvature `(|∇φ|² Δφ - ∇²φ(∇φ, ∇φ)) / |∇φ|³` at `x` of the level set of `φ` through
`x`, for the normal `∇φ / |∇φ|`. -/
noncomputable def meanCurvature {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((∑ i : Fin n,
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) *
      ‖gradient φ x‖ ^ 2 - fderiv ℝ (fderiv ℝ φ) x (gradient φ x) (gradient φ x)) /
    ‖gradient φ x‖ ^ 3

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ r : ℝ, 0 < r → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
      Bornology.IsBounded {x | φ x < 0} →
      volume {x | φ x < 0} = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (∀ p, φ p = 0 → ∃ c, dist c p = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y) →
        ((n : ℝ) - 1 + ((n : ℝ) - 1) / r) *
            (μH[(n : ℝ) - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤
          ∫ x in φ ⁻¹' {0}, (meanCurvature φ x + ((n : ℝ) - 1) / r) ∂μH[(n : ℝ) - 1] := by
  sorry

end OMA.S_mo_221591
