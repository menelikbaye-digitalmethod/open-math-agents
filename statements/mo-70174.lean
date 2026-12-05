import Mathlib
/-! # Infinite Linear Programming
https://mathoverflow.net/questions/70174 -/
namespace OMA.S_mo_70174
open MeasureTheory Set

theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (S : Set (Set X)) (T : Set (Set Y)),
    μ univ = ν univ → IsPiSystem S → IsPiSystem T →
    ‹MeasurableSpace X› = MeasurableSpace.generateFrom S →
    ‹MeasurableSpace Y› = MeasurableSpace.generateFrom T →
    ρ univ = μ univ → (∀ a ∈ S, ρ (Prod.fst ⁻¹' a) = μ a) →
    (∀ b ∈ T, ρ (Prod.snd ⁻¹' b) = ν b) →
    (∀ a, MeasurableSet a → ρ (Prod.fst ⁻¹' a) = μ a) ∧
    (∀ b, MeasurableSet b → ρ (Prod.snd ⁻¹' b) = ν b) ∧
    (∀ f : C(X, ℝ), ∫ z, f z.1 ∂ρ = ∫ x, f x ∂μ) ∧
    (∀ g : C(Y, ℝ), ∫ z, g z.2 ∂ρ = ∫ y, g y ∂ν) := by sorry
end OMA.S_mo_70174
