import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Is the Fourier transform of a measurable function as a tempered distribution necessarily a complex Borel measure?

Source: https://mathoverflow.net/questions/326935

Let `u ∈ S'(ℝ^n)` be a tempered distribution represented by a measurable function on `ℝ^n`.
This formalizes the question of whether its distributional Fourier transform `𝓕 u` is always
represented by a complex Borel measure on `ℝ^n`.
-/

namespace OMA.S_mo_326935

open scoped SchwartzMap
open MeasureTheory FourierTransform

/-- A tempered distribution `T` on `ℝ^n` is represented by a complex Borel measure if there exists
a `ℂ`-valued Borel vector measure `μ` such that `T φ = ∫ φ dμ` for every Schwartz function `φ`. -/
def IsComplexMeasureRep {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  ∃ μ : VectorMeasure (EuclideanSpace ℝ (Fin n)) ℂ,
    ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      T φ = ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

theorem main :
    ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)),
      Measurable u →
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun x => φ x * u x) ∧ T φ = ∫ x, φ x * u x) →
      IsComplexMeasureRep (𝓕 T) := by
  sorry

end OMA.S_mo_326935
