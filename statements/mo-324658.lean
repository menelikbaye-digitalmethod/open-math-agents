import Mathlib

/-!
# Coarea inequality for metric spaces

MathOverflow question 324658 asks which spaces and dimensions the Eilenberg inequality covers.
Theorem 1.1 of Esmayli and Hajłasz, *The coarea inequality*, allows arbitrary metric spaces,
arbitrary subsets, and real dimensions `0 ≤ m ≤ n`. We use the Borel σ-algebras of the given
metrics. Quantification over every Lipschitz bound includes the optimal Lipschitz constant.
-/

namespace OMA.S_mo_324658

open MeasureTheory
open scoped ENNReal

/-- The unit ball volume factor extended to real dimensions. -/
noncomputable def omega (d : ℝ) : ℝ :=
  Real.pi ^ (d / 2) / Real.Gamma (d / 2 + 1)

/-- Each covering set of diameter D has cost ω(d) (D/2)^d. -/
noncomputable def normalizedHausdorffMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (d : ℝ) : Measure X :=
  ENNReal.ofReal (omega d / (2 : ℝ) ^ d) • Measure.hausdorffMeasure d

/-- The upper integral is the infimum of the integrals of measurable functions dominating g everywhere. -/
noncomputable def upperIntegral {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (g : Y → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (h : Y → ℝ≥0∞) (_ : Measurable h) (_ : g ≤ h), ∫⁻ y, h y ∂μ

theorem main :
    ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
      (f : X → Y) (L : NNReal), LipschitzWith L f →
      ∀ (A : Set X) (m n : ℝ), 0 ≤ m → m ≤ n →
        upperIntegral (normalizedHausdorffMeasure m)
          (fun y => normalizedHausdorffMeasure (n - m) (A ∩ f ⁻¹' {y})) ≤
        (L : ℝ≥0∞) ^ m * ENNReal.ofReal (omega (n - m) * omega m / omega n) *
          normalizedHausdorffMeasure n A := by
  sorry

end OMA.S_mo_324658
