import Mathlib

/-!
# Shear coordinates, lambda lengths, cluster variables
[Source](https://mathoverflow.net/questions/261265)
-/

namespace OMA.S_mo_261265

/-- An ideal quadrilateral in the upper half-plane `ℍ²` with four ideal
vertices `x₁ < x₂ < x₃ < x₄` on `ℝ ⊂ ∂ℍ²`, decorated by horocycles of
Euclidean diameters `h₁, h₂, h₃, h₄ > 0`. -/
structure DecoratedIdealQuad where
  x₁ : ℝ
  x₂ : ℝ
  x₃ : ℝ
  x₄ : ℝ
  h₁ : ℝ
  h₂ : ℝ
  h₃ : ℝ
  h₄ : ℝ
  hx₁₂ : x₁ < x₂
  hx₂₃ : x₂ < x₃
  hx₃₄ : x₃ < x₄
  hh₁ : 0 < h₁
  hh₂ : 0 < h₂
  hh₃ : 0 < h₃
  hh₄ : 0 < h₄

/-- Penner's lambda length `exp(δ / 2)` between two horocycles at `xᵢ, xⱼ ∈ ℝ`
of Euclidean diameters `hᵢ, hⱼ > 0` in the upper half-plane model. -/
noncomputable def lambdaLength (xᵢ xⱼ hᵢ hⱼ : ℝ) : ℝ :=
  |xⱼ - xᵢ| / Real.sqrt (hᵢ * hⱼ)

/-- Thurston's shear coordinate along the diagonal `(x₁, x₃)`: under the
Möbius transformation `T(z) = (z - x₁) / (x₃ - z)` sending `(x₁, x₃)` to
`(0, ∞)`, the hyperbolic perpendiculars from `x₂` and `x₄` to `(0, ∞)` land
at heights `|T(x₂)|` and `|T(x₄)|`, and the shear coordinate is the signed
hyperbolic distance `log(|T(x₄)| / |T(x₂)|)` between them. -/
noncomputable def shearCoord (q : DecoratedIdealQuad) : ℝ :=
  Real.log (((q.x₄ - q.x₁) / (q.x₄ - q.x₃)) / ((q.x₂ - q.x₁) / (q.x₃ - q.x₂)))

/-- The cluster X-variable along the diagonal `(x₁, x₃)`, given by the
cross-ratio of the boundary lambda lengths. -/
noncomputable def clusterX (q : DecoratedIdealQuad) : ℝ :=
  (lambdaLength q.x₁ q.x₄ q.h₁ q.h₄ * lambdaLength q.x₂ q.x₃ q.h₂ q.h₃) /
    (lambdaLength q.x₃ q.x₄ q.h₃ q.h₄ * lambdaLength q.x₁ q.x₂ q.h₁ q.h₂)

theorem main :
    (∀ q : DecoratedIdealQuad,
      lambdaLength q.x₁ q.x₃ q.h₁ q.h₃ * lambdaLength q.x₂ q.x₄ q.h₂ q.h₄ =
        lambdaLength q.x₁ q.x₂ q.h₁ q.h₂ * lambdaLength q.x₃ q.x₄ q.h₃ q.h₄ +
          lambdaLength q.x₂ q.x₃ q.h₂ q.h₃ * lambdaLength q.x₁ q.x₄ q.h₁ q.h₄ ∧
      Real.exp (shearCoord q) = clusterX q) ∧
    (∃ q : DecoratedIdealQuad, shearCoord q ≠ clusterX q) ∧
    (∃ q₁ q₂ : DecoratedIdealQuad,
      q₁.x₁ = q₂.x₁ ∧ q₁.x₂ = q₂.x₂ ∧ q₁.x₃ = q₂.x₃ ∧ q₁.x₄ = q₂.x₄ ∧
      shearCoord q₁ = shearCoord q₂ ∧
      lambdaLength q₁.x₁ q₁.x₃ q₁.h₁ q₁.h₃ ≠ lambdaLength q₂.x₁ q₂.x₃ q₂.h₁ q₂.h₃) := by
  sorry

end OMA.S_mo_261265
