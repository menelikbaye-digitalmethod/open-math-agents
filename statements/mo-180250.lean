import Mathlib

namespace OMA.S_mo_180250

def IsInfiniteDimensionalGroup (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop :=
  ∀ n : ℕ, ∃ φ : Fin n → (ℝ →+ G),
    (∀ i, Continuous (φ i)) ∧
    ∀ c : Fin n → ℝ, (∀ t : ℝ, ∑ i, φ i (c i * t) = 0) → ∀ i, c i = 0

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [T2Space G]
      [IsTopologicalAddGroup G] [CompactSpace G] [ConnectedSpace G]
      (H : AddSubgroup G),
      IsClosed (H : Set G) →
      IsConnected (H : Set G) →
      IsInfiniteDimensionalGroup G →
      IsInfiniteDimensionalGroup (G ⧸ H) →
      ∃ (U : Set (G ⧸ H)), IsOpen U ∧ U.Nonempty ∧
        ∃ (s : U → G), Continuous s ∧
          ∀ u : U, QuotientAddGroup.mk (s u) = u.1 := by
  sorry

end OMA.S_mo_180250
