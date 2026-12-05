import Mathlib

/-!
# Are harmonic mappings non-singular outside a set of measure zero?

Source: https://mathoverflow.net/questions/238755
Credit: @leonidasbuechler

The question: let `g` be a smooth Riemannian metric on the closed unit disk `𝔻ⁿ`, let
`f : 𝔻ⁿ → ℝⁿ` be a smooth orientation-preserving immersion and let `ω : 𝔻ⁿ → ℝⁿ` be the
harmonic map (from `(𝔻ⁿ, g)` to Euclidean `ℝⁿ`) solving the Dirichlet problem with
`ω = f` on `∂𝔻ⁿ`. Must `dω` be invertible outside a set of measure zero in `𝔻ⁿ`?

This file states the affirmative answer.

Conventions (standard readings, chosen here):
* `𝔻ⁿ` is the closed unit ball of `EuclideanSpace ℝ (Fin n)`. A smooth metric on the closed
  disk is given by its coefficient functions `g i j`, assumed smooth on all of `ℝⁿ` (every
  smooth function on the closed disk extends smoothly to `ℝⁿ`), symmetric, and positive
  definite at every point of the closed disk. Likewise `f` is smooth on `ℝⁿ` and its
  differential has positive determinant (immersion + orientation preserving) at every point
  of the closed disk.
* A map into Euclidean `ℝⁿ` is harmonic for `g` iff each component `u = ω k` satisfies the
  Laplace-Beltrami equation `Δ_g u = 0`, written in divergence form
  `∑ᵢ ∂ᵢ (√(det g) ∑ⱼ gⁱʲ ∂ⱼ u) = 0`, where `gⁱʲ` is the inverse matrix
  (dividing by `√(det g) > 0` does not change the equation).
* `ω` (called `w` in `main`) is only assumed continuous on the closed disk, `C²` on the open disk, harmonic in the
  open disk and equal to `f` on the boundary sphere. By the maximum principle there is at
  most one such `ω`, and the classical Dirichlet theory gives one (smooth up to the
  boundary), so this is exactly the harmonic map of the question.
* Measure zero means Lebesgue measure; the boundary sphere is a null set, so it suffices to
  look at the open disk.
-/

namespace OMA.S_mo_238755

open MeasureTheory Metric
open scoped ContDiff

/-- Euclidean `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The coefficient matrix of the metric at a point. -/
def metricMatrix {n : ℕ} (g : Fin n → Fin n → E n → ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g i j x

/-- The `i`-th partial derivative of a real function on `ℝⁿ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (u : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The Laplace-Beltrami operator of the metric `g`, times `√(det g)`:
`∑ᵢ ∂ᵢ (√(det g) ∑ⱼ gⁱʲ ∂ⱼ u)`. -/
noncomputable def scaledLaplaceBeltrami {n : ℕ} (g : Fin n → Fin n → E n → ℝ)
    (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y => Real.sqrt (metricMatrix g y).det *
    ∑ j : Fin n, (metricMatrix g y)⁻¹ i j * partialDeriv j u y) x

theorem main :
    ∀ (n : ℕ) (g : Fin n → Fin n → E n → ℝ) (f w : E n → E n),
      -- `g` is a smooth Riemannian metric on the closed disk
      (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ i j x, g i j x = g j i x) →
      (∀ x ∈ closedBall (0 : E n) 1, (metricMatrix g x).PosDef) →
      -- `f` is a smooth orientation-preserving immersion of the closed disk
      ContDiff ℝ ∞ f →
      (∀ x ∈ closedBall (0 : E n) 1,
        0 < LinearMap.det ((fderiv ℝ f x : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)) →
      -- `w` is the harmonic map with boundary values `f`
      ContinuousOn w (closedBall (0 : E n) 1) →
      ContDiffOn ℝ 2 w (ball (0 : E n) 1) →
      (∀ x ∈ ball (0 : E n) 1, ∀ k : Fin n,
        scaledLaplaceBeltrami g (fun y => w y k) x = 0) →
      (∀ x ∈ sphere (0 : E n) 1, w x = f x) →
      -- then `dw` is invertible outside a Lebesgue null set
      volume {x : E n | x ∈ ball (0 : E n) 1 ∧
        LinearMap.det ((fderiv ℝ w x : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) = 0} = 0 := by
  sorry

end OMA.S_mo_238755
