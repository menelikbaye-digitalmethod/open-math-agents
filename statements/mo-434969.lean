import Mathlib
/-! # Optimal transport: disintegration and a measurable modification
Source: https://mathoverflow.net/questions/434969
-/
namespace OMA.S_mo_434969
open MeasureTheory Set

theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (π : Measure (X × Y)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π],
    π.fst = μ → π.snd = ν → ∀ (c : X × Y → ℝ) (ψ : X → EReal) (φ : Y → EReal),
    Measurable c → (∀ z, 0 ≤ c z) → Measurable ψ → (∀ x, ψ x ≠ ⊤) → (∀ y, φ y ≠ ⊤) →
    ∀ S : Set (X × Y), (∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n)) ∧ S = ⋃ n, K n) → π S = 1 →
    (∀ z ∈ S, ψ z.1 ≠ ⊥ ∧ φ z.2 ≠ ⊥ ∧ (φ z.2).toReal - (ψ z.1).toReal = c z) →
    ∃ f : Y → EReal, Measurable f ∧ f =ᵐ[ν] φ := by sorry
end OMA.S_mo_434969
