import Mathlib

/-! Source: Olaf Müller, https://mathoverflow.net/questions/413334 (CC BY-SA).
Transport along the bijection gives a multiplication and its identity on A × A.
The unit w is the element represented by (a,u). -/

namespace OMA.S_mo_413334

def HasProduct (A : Type) [Ring A] : Prop :=
  ∃ (M : Type) (_ : Monoid M) (e : A × A ≃ M), ∀ (a : A) (u : Aˣ),
    ∃ w : Mˣ, (w : M) = e (a, (u : A)) ∧ ∀ b v : A, ∃ z : A,
      (w : M) * e (b,v) * ((w⁻¹ : Mˣ) : M) = e ((u : A) * b * ((u⁻¹ : Aˣ) : A), z)

theorem main : (∀ (𝕜 A : Type) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A],
    HasProduct A ↔ ∀ (u : Aˣ) (b : A), (u : A) * b * ((u⁻¹ : Aˣ) : A) = b) ∧
    ¬ HasProduct (Matrix (Fin 2) (Fin 2) ℝ) := by sorry

end OMA.S_mo_413334
