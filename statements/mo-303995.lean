import Mathlib

/-! Source: https://mathoverflow.net/questions/303995 -/

namespace OMA.S_mo_303995

/-- Every clopen subset in the subspace topology is the restriction of
an ambient clopen subset. -/
def Lifts {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ L : Set A, IsClopen L → ∃ H : Set X, IsClopen H ∧ Subtype.val ⁻¹' H = L

/-- It suffices that the compact ambient space be Hausdorff and totally
disconnected. Under this condition neither individual lifting hypothesis
is needed for the intersection or union to have the lifting property. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TotallyDisconnectedSpace X] (Y Z : Set X),
      IsClosed Y → IsClosed Z → Lifts (Y ∩ Z) ∧ Lifts (Y ∪ Z) := by sorry

end OMA.S_mo_303995
