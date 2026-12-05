import Mathlib

namespace OMA.S_mo_308148

open CantorBendixson Set

universe u

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∀ s : Set X, @MeasurableSet X (borel X) s) ↔
        ∃ a : Ordinal.{u}, Countable a.ToType ∧ iteratedDerivedSet (univ : Set X) a = ∅ := by
  sorry

end OMA.S_mo_308148
