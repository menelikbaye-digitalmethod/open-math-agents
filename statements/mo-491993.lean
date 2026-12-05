import Mathlib

namespace OMA.S_mo_491993

/-- The axioms for a continuous conjugate-linear involution reversing products. -/
def IsBanachInvolution {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (s : A → A) : Prop :=
  Continuous s ∧ Function.Involutive s ∧
    (∀ a b, s (a + b) = s a + s b) ∧
    (∀ z : ℂ, ∀ a, s (z • a) = star z • s a) ∧
    (∀ a b, s (a * b) = s b * s a)

def HasSandwiches {A : Type} [NormedRing A] (s : A → A) : Prop :=
  ∀ a, ∃ b c : A, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ s b * a * c = s c * s a * b ∧ ‖s b * a * c‖ = ‖a‖

/-- Does the norm-preserving self-adjoint sandwich property imply the C-star identity? -/
theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
      (s : A → A), IsBanachInvolution s → HasSandwiches s →
      ∀ a : A, ‖s a * a‖ = ‖a‖ * ‖a‖ := by
  sorry

end OMA.S_mo_491993
