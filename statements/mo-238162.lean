import Mathlib
/-! # Hilbert Transform and multiplier in ℂ(X)
https://mathoverflow.net/questions/238162 -/
namespace OMA.S_mo_238162
open MeasureTheory
open scoped FourierTransform
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)
noncomputable def symbol (x : ℝ) : ℂ := if x < 0 then Complex.I else -Complex.I
theorem main : ∀ (P Q : Polynomial ℂ) (_ : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0),
    let R := fun x : ℝ => P.eval (x : ℂ) / Q.eval (x : ℂ)
    (∀ A : ℝ, ∃ B : ℝ, ∀ x : ℝ, B ≤ |x| → A ≤ ‖R x‖) →
    ∀ f g : L2, (∀ᵐ ξ : ℝ, (𝓕 g : L2) ξ = symbol ξ * (𝓕 f : L2) ξ) →
    (∀ᵐ x : ℝ, g x = R x * f x) →
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, (∀ x : ℝ, B ≤ |x| → A ≤ ‖R x‖) ∧
      ∀ b : ℝ, (∀ x : ℝ, b ≤ |x| → A ≤ ‖R x‖) →
      ENNReal.ofReal A * eLpNorm ({x : ℝ | b ≤ |x|}.indicator (fun x => f x)) 2 volume ≤ ‖f‖ₑ := by sorry
end OMA.S_mo_238162
