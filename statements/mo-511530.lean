import Mathlib

/-!
# Equivalence of sets of invariant measures on homogenous spaces

Source: https://mathoverflow.net/questions/511530
Credit: @marcusbuffett
-/

namespace OMA.S_mo_511530

open scoped BigOperators

open MeasureTheory

def InvariantRadon (G : Type) [Group G] [TopologicalSpace G] (A B : Subgroup G) :=
  letI : MeasurableSpace (G ⧸ B) := borel (G ⧸ B)
  { μ : Measure (G ⧸ B) // μ.Regular ∧ μ.InnerRegular ∧
    ∀ a ∈ A, ∀ s : Set (G ⧸ B), MeasurableSet s →
      μ ((fun x : G ⧸ B => a • x) ⁻¹' s) = μ s }

-- Inversion identifies the right action on A\G with the left action on G/A,
-- with each acting element replaced by its inverse.
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] (A B : Subgroup G),
      IsClosed (A : Set G) → IsClosed (B : Set G) →
        Nonempty (InvariantRadon G A B ≃ InvariantRadon G B A) := by
  sorry

end OMA.S_mo_511530
