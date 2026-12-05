import Mathlib
/-! # Explicit construction of Fubini Study Metric
https://mathoverflow.net/questions/365743

In homogeneous tangent coordinates `(z,v)` the position and velocity of a lift
change to `(c • z, c • v + d • z)` upon multiplying the lift by a scalar curve.
The horizontal representative is obtained by subtracting the component along z.
-/
namespace OMA.S_mo_365743
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable def horizontal (z v : E) := v - (inner ℂ z v / inner ℂ z z) • z
noncomputable def fs (z v w : E) := inner ℂ (horizontal z v) (horizontal z w) / inner ℂ z z

theorem main : ∀ (n : ℕ) (z v w : EuclideanSpace ℂ (Fin (n+1))), z ≠ 0 →
  inner ℂ z (horizontal z v) = 0 ∧
  (∀ c d e : ℂ, c ≠ 0 → fs (c • z) (c • v + d • z) (c • w + e • z) = fs z v w) ∧
  ((fs z v v).re > 0 ↔ ¬ ∃ a : ℂ, v = a • z) ∧
  (∀ U : EuclideanSpace ℂ (Fin (n+1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n+1)), fs (U z) (U v) (U w) = fs z v w) := by sorry
end OMA.S_mo_365743
