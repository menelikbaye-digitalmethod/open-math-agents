import Mathlib

/-!
# Is area controlled by total absolute Gauss curvature?

Source: https://mathoverflow.net/questions/503862

Question: consider a smooth closed hypersurface contained in the unit ball of `ℝⁿ`. Can its
`(n - 1)`-volume be bounded by a function of the integral of its absolute Gauss curvature?
`main` states the positive answer: every bound `C` on the total absolute Gauss curvature gives a
bound `A` on the `(n - 1)`-volume.

Conventions:
* A closed (compact, without boundary, embedded) smooth hypersurface `M ⊆ ℝⁿ` is written as the
  regular zero set `M = φ⁻¹(0)` of a smooth function `φ : ℝⁿ → ℝ`, i.e. `dφ ≠ 0` on `M`. Every
  compact smooth hypersurface of `ℝⁿ` arises this way, and a regular zero set inside the closed
  unit ball is compact.
* The Gauss curvature of a hypersurface is the Gauss–Kronecker curvature `K`, the product of its
  `n - 1` principal curvatures. On a regular zero set `|K| = |det B| / |∇φ|ⁿ⁺¹`, where `B` is the
  bordered Hessian of `φ`, the `(n + 1) × (n + 1)` matrix `(∂ᵢ∂ⱼφ, ∂ᵢφ; ∂ⱼφ, 0)`.
* The `(n - 1)`-volume is the `(n - 1)`-dimensional Hausdorff measure `μH[n - 1]`; Mathlib's
  normalization differs from surface measure by a positive factor depending only on `n`, which
  does not affect the question. The integral of `|K|` is taken for the same measure, with values
  in `[0, ∞]`.
* Bounded by a function of the total absolute curvature is read as: the `(n - 1)`-volume is
  bounded in terms of an upper bound for the total absolute curvature, i.e. by a nondecreasing
  function of it with finite values.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_503862

open scoped ContDiff ENNReal
open MeasureTheory

/-- The bordered Hessian of `φ` at `x`, indexed by `Option (Fin n)`: the index `none` borders the
Hessian `∂ᵢ∂ⱼφ` by the gradient `∂ᵢφ` and has diagonal entry `0`. -/
noncomputable def borderedHessian {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  fun a b =>
    match a, b with
    | some i, some j =>
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    | some i, none => fderiv ℝ φ x (EuclideanSpace.single i 1)
    | none, some j => fderiv ℝ φ x (EuclideanSpace.single j 1)
    | none, none => 0

/-- The absolute Gauss–Kronecker curvature `|det B| / |∇φ|ⁿ⁺¹` of the zero set of `φ` at `x`. -/
noncomputable def absGaussCurvature {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |(borderedHessian φ x).det| / ‖fderiv ℝ φ x‖ ^ (n + 1)

theorem main :
    ∀ (n : ℕ) (C : ℝ≥0∞), C < ⊤ → ∃ A : ℝ≥0∞, A < ⊤ ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ →
        (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
        φ ⁻¹' {0} ⊆ Metric.closedBall 0 1 →
        ∫⁻ x in φ ⁻¹' {0}, ENNReal.ofReal (absGaussCurvature φ x) ∂μH[(n : ℝ) - 1] ≤ C →
          μH[(n : ℝ) - 1] (φ ⁻¹' {0}) ≤ A := by
  sorry

end OMA.S_mo_503862
