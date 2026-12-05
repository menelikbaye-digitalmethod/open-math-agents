import Mathlib

/-! # Criteria for containment in a probability null ideal
Source: https://mathoverflow.net/questions/478468

For an arbitrary Borel sigma-ideal on a Polish space we give sufficient and
necessary conditions. Missing a point suffices (Dirac measure). More generally,
a continuous injective copy of the unit interval meeting each ideal member in
only countably many points suffices, even if the ideal covers the space.
Necessarily a compact set lies outside the ideal. For countably cofinal ideals,
properness is equivalent to containment in a probability null ideal.
-/
namespace OMA.S_mo_478468

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
      [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)),
      (∀ s ∈ I, MeasurableSet s) →
      (∅ ∈ I) →
      (∀ s ∈ I, ∀ t, MeasurableSet t → t ⊆ s → t ∈ I) →
      (∀ f : ℕ → Set X, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I) →
      ((∃ x : X, ∀ s ∈ I, x ∉ s) →
        ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ∧
      ((∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) → ∃ K : Set X, IsCompact K ∧ K ∉ I) ∧
      ((∃ f : unitInterval → X, Continuous f ∧ Function.Injective f ∧
          ∀ s ∈ I, (s ∩ Set.range f).Countable) →
        ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ∧
      ((∃ f : ℕ → Set X, (∀ n, f n ∈ I) ∧
          ∀ s ∈ I, ∃ n, s ⊆ f n) →
        ((∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ↔ Set.univ ∉ I)) := by
  sorry
end OMA.S_mo_478468
