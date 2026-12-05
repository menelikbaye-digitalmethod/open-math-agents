import Mathlib

/-! # Turning a Frobenius algebra into a symmetric algebra via tensor products
Source: https://mathoverflow.net/questions/443355
-/
namespace OMA.S_mo_443355
abbrev A := ℚ × ℚ
abbrev T := TensorProduct ℚ ℚ ℚ

def H : Submodule ℚ (ℚ →ₗ[ℚ] ℚ) where
  carrier := {f | ∀ a : A, ∀ x : ℚ, f (a.1 * x) = a.2 * f x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a x
    simp [hf a x, hg a x, mul_add]
  smul_mem' := by
    intro c f hf a x
    change c * f (a.1 * x) = a.2 * (c * f x)
    rw [hf a x]; ring

/-- A has a symmetric Frobenius functional, but no twisted algebra or action
on the underlying tensor space of the two modules can realize the alleged
degree-zero isomorphism (even as a bijection). -/
theorem main : FiniteDimensional ℚ A ∧
    (∃ l : A →ₗ[ℚ] ℚ, (∀ a b, l (a*b) = l (b*a)) ∧
      ∀ a, (∀ b, l (a*b) = 0) → a = 0) ∧
    ∀ (B : Type) [Ring B] [Algebra ℚ B] [Module B T],
      ¬ Nonempty ((T →ₗ[B] T) ≃ TensorProduct ℚ H H) := by sorry
end OMA.S_mo_443355
