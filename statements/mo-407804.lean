import Mathlib

/-!
# Integrating a tempered-distribution-valued function through a Hilbert space
Source: https://mathoverflow.net/questions/407804

When the distribution-valued map has a Bochner-integrable representative in
a continuously embedded Hilbert space, integrate there. A tempered distribution
is then characterized uniquely by integrating each of its scalar pairings
against a Schwartz function. Uniqueness makes the answer independent of
which Hilbert space was used.
-/

open MeasureTheory SchwartzMap

namespace OMA.S_mo_407804

theorem main :
    ∀ {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (d : ℕ) (j : H →L[ℂ] TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)
      (Φ : Ω → TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) (f : Ω → H),
      Integrable f μ → (∀ᵐ ω ∂μ, j (f ω) = Φ ω) →
      ∃! T : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ,
        ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
          T φ = ∫ ω, Φ ω φ ∂μ := by
  sorry

end OMA.S_mo_407804
