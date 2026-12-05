import Mathlib

/-! # Topological measure theory on spaces that are not completely regular
Source: https://mathoverflow.net/questions/471946
-/

open MeasureTheory
namespace OMA.S_mo_471946

def observationTopology : TopologicalSpace Bool where
  IsOpen s := false ∈ s → true ∈ s
  isOpen_univ := by simp
  isOpen_inter := fun _ _ hs ht h => ⟨hs h.1, ht h.2⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨s, hs, hf⟩ := h
    exact ⟨s, hs, hS s hs hf⟩

theorem main :
    letI : TopologicalSpace Bool := observationTopology
    letI : MeasurableSpace Bool := borel Bool
    (∀ s : Set Bool, MeasurableSet s) ∧
    (IsClosed ({false} : Set Bool) ∧ true ∉ ({false} : Set Bool) ∧
      ∀ f : Bool → ℝ, Continuous f → f false = f true) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Set Ω) [DecidablePred (· ∈ E)], MeasurableSet E →
      let X : Ω → Bool := fun ω => decide (ω ∈ E)
      Measurable X ∧ IsProbabilityMeasure (Measure.map X P) ∧
        Measure.map X P {true} = P E ∧ Measure.map X P {false} = P Eᶜ) := by
  sorry

end OMA.S_mo_471946
