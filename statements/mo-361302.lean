import Mathlib
/-! # Conditions for absolute continuity in the Bochner-Schwartz theorem
https://mathoverflow.net/questions/361302

A sufficient condition, allowing singular spatial distributions, is that the spatial distribution is a finite positive measure. Its Fourier transform is then represented by a bounded continuous function (hence the positive spectral measure has a bounded continuous density).
-/
namespace OMA.S_mo_361302
open MeasureTheory FourierTransform
open scoped SchwartzMap RealInnerProductSpace
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (ν : Measure (E n)) [IsFiniteMeasure ν],
    ∃ g : E n → ℂ, Continuous g ∧ (∀ x, ‖g x‖ ≤ ν.real Set.univ) ∧
      ∀ φ : SchwartzMap (E n) ℂ,
        (∫ x, (𝓕 φ) x ∂ν) = ∫ y, φ y * g y := by sorry
end OMA.S_mo_361302
