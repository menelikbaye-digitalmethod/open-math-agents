import Mathlib

/-!
# Is there an equivalent condition for Borel projections being Borel?

Source: https://mathoverflow.net/questions/472837

The first projection of a Borel subset of a product of Polish spaces is
Borel exactly when its complement is the first projection of a closed
subset of the first space times Baire space.
-/

namespace OMA.S_mo_472837

theorem main :
    ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
      [PolishSpace X] [PolishSpace Y]
      [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
      (B : Set (X × Y)), MeasurableSet B →
      (MeasurableSet (Prod.fst '' B) ↔
        ∃ C : Set (X × (ℕ → ℕ)), IsClosed C ∧ Prod.fst '' C = (Prod.fst '' B)ᶜ) := by
  sorry

end OMA.S_mo_472837
