import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Is every vector field a gradient vector field with respect to a pseudo metric?

Source: https://mathoverflow.net/questions/272500/is-every-vector-field-a-gradient-vector-field-with-respect-to-a-pseudo-metric
(Ali Taghavi, 18 June 2017; CC BY-SA 3.0).
Credit: @dzako

Question (revised version in the post): Assume that `X` is a smooth vector field on an open
manifold `M`, for example `ℝ²`. Is there a non-degenerate pseudo-Riemannian metric `g` on `M`
such that `X` is a gradient vector field (i.e., `g(X, ·) = df` for some smooth `f : M → ℝ`)?

Conventions:
* We take `M = ℝ²`, modeled as `EuclideanSpace ℝ (Fin 2)`.
* A smooth vector field on `ℝ²` is a `C^∞` map `X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`.
* A smooth non-degenerate pseudo-Riemannian metric on `ℝ²` is a `C^∞` field of symmetric,
  non-degenerate continuous bilinear forms
  `g : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)`.
* `X` is a gradient vector field with respect to `g` if there exists a `C^∞` function
  `f : EuclideanSpace ℝ (Fin 2) → ℝ` such that `g p (X p) v = fderiv ℝ f p v` for all `p, v`.
* `main` states the affirmative answer on `ℝ²`: every smooth vector field on `ℝ²` is a gradient
  vector field with respect to some smooth non-degenerate pseudo-Riemannian metric on `ℝ²`.
-/

namespace OMA.S_mo_272500

open scoped ContDiff

/-- A smooth (`C^∞`) field of symmetric, non-degenerate bilinear forms on `ℝ²`, i.e., a smooth
pseudo-Riemannian metric on `ℝ²`. -/
def IsPseudoRiemannianMetric
    (g : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) : Prop :=
  ContDiff ℝ ∞ g ∧
  (∀ p u v, g p u v = g p v u) ∧
  (∀ p u, (∀ v, g p u v = 0) → u = 0)

/-- Affirmative answer to MathOverflow 272500 on `M = ℝ²`: every smooth vector field on `ℝ²`
is the gradient of some smooth function with respect to some smooth non-degenerate
pseudo-Riemannian metric on `ℝ²`. -/
theorem main :
    ∀ (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ X →
      ∃ (g : EuclideanSpace ℝ (Fin 2) →
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
        (f : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsPseudoRiemannianMetric g ∧
        ContDiff ℝ ∞ f ∧
        ∀ p v, g p (X p) v = fderiv ℝ f p v := by
  sorry

end OMA.S_mo_272500
