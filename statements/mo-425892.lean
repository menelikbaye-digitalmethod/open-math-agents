import Mathlib

/-!
# Uniqueness of a moment style problem

Let `f ∈ L¹(-1, 1)` be a complex-valued integrable function satisfying
`∫ x in (-1 : ℝ)..1, f x * x^n * (x + I)^n = 0` for all `n : ℕ`.
Then `f = 0` almost everywhere on `(-1, 1)`.

Source: https://mathoverflow.net/questions/425892
Credit: @CydeWeys
-/

namespace OMA.S_mo_425892

theorem main : ∀ f : ℝ → ℂ,
    MeasureTheory.IntegrableOn f (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume →
    (∀ n : ℕ,
      (∫ x in (-1 : ℝ)..1, f x * (x : ℂ) ^ n * ((x : ℂ) + Complex.I) ^ n) = 0) →
    f =ᵐ[MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
  sorry

end OMA.S_mo_425892
