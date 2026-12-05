import Mathlib

namespace OMA.S_mo_469677

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable def total {Ω : Type*} (X : ℕ → ℝ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ici (1 : ℝ), X n t ω

theorem main : ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ m) (X : ℕ → ℝ → Ω → ℝ≥0∞),
    (∀ (n : ℕ) (_ : 1 ≤ n), ∀ t ≥ (1 : ℝ), ∀ ω, X n t ω ≠ ⊤) →
    (∀ (n : ℕ) (_ : 1 ≤ n), ∀ t ≥ (1 : ℝ), Measurable[F ((n : ℝ) / t)] (X n t)) →
    (∀ (n : ℕ) (_ : 1 ≤ n), ∀ ω, AEMeasurable (fun t => X n t ω) (volume.restrict (Ici 1))) →
    (∀ (n : ℕ) (_ : 1 ≤ n), ∀ ω, AEMeasurable
      (fun t : ℝ => (P⁻[X (n+1) t | F ((n : ℝ) / t)]) ω) (volume.restrict (Ici 1))) →
    (∀ (n : ℕ) (_ : 1 ≤ n), ∀ᵐ ω ∂P,
      (∫⁻ t in Ici (1 : ℝ), (P⁻[X (n+1) t | F ((n : ℝ) / t)]) ω) ≤ total X n ω) →
    ∀ (lam : ℝ≥0) (_ : 0 < lam) (N : ℕ) (_ : 2 ≤ N),
      (lam : ℝ≥0∞) * P {ω | ∃ n ∈ Set.Icc 1 N, (lam : ℝ≥0∞) < total X n ω} ≤
        ∫⁻ ω, total X 1 ω ∂P := by sorry

end OMA.S_mo_469677
