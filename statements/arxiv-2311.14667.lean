import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2311_14667

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def vertical : Space :=
  EuclideanSpace.single (2 : Fin 3) 1

/-- The tangent relation for a left translate of a horizontal line in the Heisenberg group. -/
def HorizontalAt (x d : Space) : Prop :=
  d 2 = (x 0 * d 1 - x 1 * d 0) / 2

def ContainsUnitSegment (K : Set Space) (d : Space) : Prop :=
  ∃ x : Space, HorizontalAt x d ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ K

def ContainsLine (K : Set Space) (d : Space) : Prop :=
  ∃ x : Space, HorizontalAt x d ∧ ∀ t : ℝ, x + t • d ∈ K

/-- The three statements of Theorem 2.2 of https://arxiv.org/abs/2311.14667. -/
theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ K : Set Space, IsCompact K ∧ volume K = 0 ∧
      ∀ d : Space, ‖d‖ = 1 → ε ≤ dist d vertical → ε ≤ dist d (-vertical) →
        ContainsUnitSegment K d) ∧
    (∃ K : Set Space, IsClosed K ∧ volume K = 0 ∧
      ∀ d : Space, ‖d‖ = 1 → d ≠ vertical → d ≠ -vertical → ContainsUnitSegment K d) ∧
    (∃ K : Set Space, IsClosed K ∧ volume K = 0 ∧
      ∀ d : Space, ‖d‖ = 1 → d ≠ vertical → d ≠ -vertical → ContainsLine K d) := by
  sorry

end OMA.S_arxiv_2311_14667
