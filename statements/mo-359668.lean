import Mathlib

namespace OMA.S_mo_359668

/-- MathOverflow 359668 asks whether the ordinary topology on the real line
has a subbase of nonempty sets that admits a splitting partition. Each
subbasic set must meet each block of the partition in exactly one point. -/
theorem main :
    ∃ S P : Set (Set ℝ),
      (∀ s ∈ S, IsOpen s ∧ s.Nonempty) ∧
      TopologicalSpace.generateFrom S = (inferInstance : TopologicalSpace ℝ) ∧
      ⋃₀ S = Set.univ ∧
      ⋃₀ P = Set.univ ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) ∧
      (∀ s ∈ S, ∀ p ∈ P, ∃! x : ℝ, x ∈ s ∧ x ∈ p) := by
  sorry

end OMA.S_mo_359668
