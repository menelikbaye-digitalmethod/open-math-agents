import Mathlib

/-! Source: https://mathoverflow.net/questions/320049 -/

namespace OMA.S_mo_320049

def EigenspacesSupercommute {R : Type} [Ring R] (τ : R ≃+* R) : Prop :=
  (∀ x y, τ x = x → x * y = y * x) ∧
  (∀ x y, τ x = -x → τ y = -y → x * y = -(y * x))

/-- A denominator-free identity in the multiplication and parity involution
is equivalent to the supercommutation rules when doubling is injective.
This includes rings in which 2 is invertible and rings such as the integers
in which division by 2 is unavailable. -/
theorem main : ∀ (R : Type) [Ring R] (τ : R ≃+* R),
    (∀ x, τ (τ x) = x) →
    Function.Injective (fun a : R => a + a) →
    (EigenspacesSupercommute τ ↔
      ∀ x y, (x * y - y * x) + (x * y - y * x) = (x - τ x) * (y - τ y)) := by sorry

end OMA.S_mo_320049
