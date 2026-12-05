import Mathlib
/-! # Finding Ω such that Ω²ω is orthogonal to conformal Killing fields on the round sphere
https://mathoverflow.net/questions/380717

Negative answer in the embedded unit-sphere model. The smooth intrinsic one-form is obtained
by restricting the ambient form `-y dx + x dy` to tangent vectors. The family `ck A b`, with
`⟪A x, x⟫ = 0` for all `x`, is the usual description by rotations and spherical gradients of
linear functions. The measure `volume.toSphere` is round surface area. An admissible smooth
rescaling can be taken to have positive Ω (by taking the positive square root of Ω²), but
we rule out even all continuous positive Ω, without imposing the isometry condition.
-/
namespace OMA.S_mo_380717
open Metric MeasureTheory
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := sphere (0 : E) 1
def omega (p : S) (v : E) : ℝ := -(p.val 1) * v 0 + p.val 0 * v 1
noncomputable def ck (A : E →ₗ[ℝ] E) (b : E) (p : S) : E := A p.val + (b - inner ℝ b p.val • p.val)
theorem main : ¬ ∃ Ω : S → ℝ, Continuous Ω ∧ (∀ p, 0 < Ω p) ∧
  ∀ (A : E →ₗ[ℝ] E), (∀ x, inner ℝ (A x) x = 0) → ∀ b : E,
    (∫ p : S, (Ω p)^2 * omega p (ck A b p) ∂volume.toSphere) = 0 := by sorry
end OMA.S_mo_380717
