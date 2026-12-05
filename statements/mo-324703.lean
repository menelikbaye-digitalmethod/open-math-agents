import Mathlib

/-! Source: https://mathoverflow.net/questions/324703 -/

namespace OMA.S_mo_324703

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable def sampleValues {X : Type} {n : ℕ} (x : Fin n → X) : Finset X :=
  by classical exact Finset.univ.image x

noncomputable def empirical {X : Type} [MeasurableSpace X] {n : ℕ}
    (x : Fin n → X) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

/-- Couplings of empirical measures are exactly finite nonnegative tables on the distinct sample values with the empirical marginals. -/
theorem main : ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (n m : ℕ)
    [NeZero n] [NeZero m] (x : Fin n → X) (y : Fin m → Y)
    (γ : Measure (X × Y)),
    ((γ.map Prod.fst = empirical x ∧ γ.map Prod.snd = empirical y) ↔
      ∃ w : X × Y → ℝ≥0∞,
        γ = ∑ z ∈ (sampleValues x) ×ˢ (sampleValues y), w z • Measure.dirac z ∧
        (∑ z ∈ (sampleValues x) ×ˢ (sampleValues y), w z • Measure.dirac z.1) = empirical x ∧
        (∑ z ∈ (sampleValues x) ×ˢ (sampleValues y), w z • Measure.dirac z.2) = empirical y) := by sorry

end OMA.S_mo_324703
