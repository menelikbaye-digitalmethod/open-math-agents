import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

/-!
# Covering the unit 2-sphere with great circles

Source: https://mathoverflow.net/questions/316838

Let $S^2$ be the unit 2-dimensional sphere in $\mathbb{R}^3$. Is there a way to cover $S^2$ with
great circles such that each point on $S^2$ has 1 or 2 great circles that go through it?
-/

namespace OMA.S_mo_316838

/-- A great circle on the unit 2-sphere `S² ⊂ ℝ³` is the intersection of `S²` with a plane
through the origin, i.e., the set of unit vectors orthogonal to some nonzero vector `u ∈ ℝ³`. -/
def IsGreatCircle (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
    C = {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ inner ℝ u x = 0}

/-- Can the unit 2-sphere `S²` be covered by great circles such that every point of `S²` lies on
either 1 or 2 of them? -/
theorem main :
    ∃ 𝒞 : Set (Set (EuclideanSpace ℝ (Fin 3))),
      (∀ C ∈ 𝒞, IsGreatCircle C) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 →
        ({C ∈ 𝒞 | x ∈ C}).encard = 1 ∨ ({C ∈ 𝒞 | x ∈ C}).encard = 2 := by
  sorry

end OMA.S_mo_316838
