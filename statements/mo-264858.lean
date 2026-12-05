import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_264858

noncomputable def centerWeight {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Measure E) (q : E → Fin n) (i : Fin n) : ℝ :=
  μ.real (q ⁻¹' ({i} : Set (Fin n)))

noncomputable def blend {E : Type*} {n : ℕ} (p : Fin n → E → ℝ)
    (w : Fin n → ℝ) (x : E) : ℝ := ∑ i, w i * p i x

noncomputable def expectedNegLog {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Measure E) (p : Fin n → E → ℝ) (w : Fin n → ℝ) : ℝ :=
  ∫ x, -Real.log (blend p w x) ∂μ

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
      (μ ν : Measure E) [IsProbabilityMeasure μ] [SFinite ν]
      (n : ℕ) (centers : Fin n → E) (q : E → Fin n) (K : E → ℝ) (L h : ℝ),
      Measurable q → 0 ≤ L →
      (∀ᵐ z ∂μ, dist z (centers (q z)) ≤ h) →
      (∀ u v : E, (∫ y, |K (y-u) - K (y-v)| ∂ν) ≤ L * dist u v) →
      Integrable (fun z : E × E => K (z.2-z.1)) (μ.prod ν) →
      Integrable (fun z : E × E => K (z.2-centers (q z.1))) (μ.prod ν) →
      centerWeight μ q ∈ stdSimplex ℝ (Fin n) ∧
      (∀ y : E, (∫ z, K (y-centers (q z)) ∂μ) =
        ∑ i, centerWeight μ q i * K (y-centers i)) ∧
      (∫ y, |(∫ z, K (y-z) ∂μ) - ∑ i, centerWeight μ q i * K (y-centers i)| ∂ν) ≤ L*h) ∧
    (∀ (E : Type*) [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
      (n : ℕ) (i₀ : Fin n) (p : Fin n → E → ℝ) (m M : ℝ),
      0 < m → (∀ i, Measurable (p i)) → (∀ i x, m ≤ p i x ∧ p i x ≤ M) →
      ConvexOn ℝ (stdSimplex ℝ (Fin n)) (expectedNegLog μ p) ∧
      ∃ w ∈ stdSimplex ℝ (Fin n), ∀ v ∈ stdSimplex ℝ (Fin n),
        expectedNegLog μ p w ≤ expectedNegLog μ p v) := by
  sorry

end OMA.S_mo_264858
