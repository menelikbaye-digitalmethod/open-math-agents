import Mathlib

/-! # Do position and momentum measurements determine a wave function?
https://mathoverflow.net/questions/188931

The remaining torus uniqueness question, in dimension one.
-/
namespace OMA.S_mo_188931
open MeasureTheory

theorem main : ∀ f g : AddCircle (1 : ℝ) → ℂ,
    MemLp f 2 AddCircle.haarAddCircle → MemLp g 2 AddCircle.haarAddCircle →
    (∀ᵐ x ∂AddCircle.haarAddCircle, ‖f x‖ = ‖g x‖) →
    (∀ k : ℤ, ‖fourierCoeff f k‖ = ‖fourierCoeff g k‖) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ x ∂AddCircle.haarAddCircle, g x = c * f x := by sorry
end OMA.S_mo_188931
