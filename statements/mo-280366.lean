import Mathlib
/-! # Explicit symbolic codings
https://mathoverflow.net/questions/280366 -/
namespace OMA.S_mo_280366
open MeasureTheory

def shift {k : ℕ} (x : ℤ → Fin k) (i : ℤ) := x (i+1)

def subShift {k : ℕ} {X : Set (ℤ → Fin k)} (h : ∀ x, shift x ∈ X ↔ x ∈ X) (x : X) : X := ⟨shift x.val, (h _).2 x.property⟩

theorem main : ∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω), Ergodic T μ →
    ∃ (k : ℕ) (X : Set (ℤ → Fin k)), IsClosed X ∧
    ∃ (h : ∀ x, shift x ∈ X ↔ x ∈ X) (ν : Measure X) (φ : X → Ω),
    IsProbabilityMeasure ν ∧ MeasurePreserving (subShift h) ν ν ∧ Continuous φ ∧
    Function.Surjective φ ∧ (∀ y, (φ ⁻¹' {y}).Finite) ∧
    (∀ x, φ (subShift h x) = T (φ x)) ∧ ν.map φ = μ := by sorry
end OMA.S_mo_280366
