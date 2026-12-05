import Mathlib

namespace OMA.S_arxiv_2112_11795

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Operators in the family that fix the subspace pointwise. -/
def stabilizer (S : Set (X →L[ℝ] X)) (Y : Submodule ℝ X) : Set (X →L[ℝ] X) :=
  {T | T ∈ S ∧ ∀ y ∈ Y, T y = y}

/-- Common fixed points of all operators in the pointwise stabilizer. -/
def envelope (S : Set (X →L[ℝ] X)) (Y : Submodule ℝ X) : Set X :=
  {x | ∀ T ∈ stabilizer S Y, T x = x}

/-- Proposition 2.12 of V. Ferenczi and J. Lopez-Abad, *Envelopes in Banach
spaces* (https://arxiv.org/abs/2112.11795). In a strictly convex normed space,
the pointwise stabilizer commutes with convex hull for contractive operators,
so taking their convex hull preserves the algebraic envelope. -/
theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
      (S : Set (X →L[ℝ] X)) (Y : Submodule ℝ X),
      (∀ T ∈ S, ∀ x, ‖T x‖ ≤ ‖x‖) →
      stabilizer (convexHull ℝ S) Y = convexHull ℝ (stabilizer S Y) ∧
      envelope S Y = envelope (convexHull ℝ S) Y := by
  sorry

end OMA.S_arxiv_2112_11795
