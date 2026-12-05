import Mathlib

/-!
MathOverflow 353324, Norm-controlled inverses vs uniform openness of multiplication.
Source: https://mathoverflow.net/questions/353324

The question asks whether uniformly open multiplication on a semisimple unital
commutative complex Banach algebra implies norm-controlled inversion. Semisimplicity
is injectivity of the Gelfand transform. Uniform openness means that products of
points in the two radius-ε balls contain a radius-δ ball about the product of
their centers, with δ independent of the centers. Invertible elements are units.
Mathlib's continuous-function norm on the character space is the supremum norm.
The controlling function has two nonnegative real arguments as in the question.

No answer was posted on MathOverflow when checked.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_353324

open WeakDual
open scoped NNReal

def UniformlyOpenMul (A : Type) [NormedCommRing A] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a b z : A, ‖z - a * b‖ < δ →
    ∃ x y : A, ‖x - a‖ < ε ∧ ‖y - b‖ < ε ∧ x * y = z

theorem main : ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Function.Injective (gelfandTransform ℂ A) → UniformlyOpenMul A →
    ∃ h : ℝ≥0 → ℝ≥0 → ℝ≥0, ∀ u : Aˣ,
      ‖(↑(u⁻¹) : A)‖₊ ≤ h ‖(u : A)‖₊ ‖gelfandTransform ℂ A (↑(u⁻¹) : A)‖₊ := by
  sorry

end OMA.S_mo_353324
