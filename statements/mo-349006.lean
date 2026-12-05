import Mathlib

/-! # Equivalent definitions of differential operator
https://mathoverflow.net/questions/349006 -/
namespace OMA.S_mo_349006

/-- Fiberwise comparison given the covariant jet splitting. -/
theorem main :
    ∀ (M : Type) (Γ : Type) (J A S F : M → Type)
      [∀ x, AddCommGroup (J x)] [∀ x, Module ℝ (J x)]
      [∀ x, AddCommGroup (A x)] [∀ x, Module ℝ (A x)]
      [∀ x, AddCommGroup (S x)] [∀ x, Module ℝ (S x)]
      [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
      (j : Γ → ∀ x, J x)
      (sym : ∀ x, A x →ₗ[ℝ] S x) (d : ∀ x, J x →ₗ[ℝ] A x)
      (e : ∀ x, J x ≃ₗ[ℝ] S x),
      (∀ x, (sym x).comp (d x) = (e x).toLinearMap) →
      ∀ P : Γ → ∀ x, F x,
      ((∃ q : ∀ x, J x →ₗ[ℝ] F x, ∀ u x, P u x = q x (j u x)) ↔
       (∃ Q : ∀ x, S x →ₗ[ℝ] F x, ∀ u x, P u x = Q x (e x (j u x)))) ∧
      ((∃ q : ∀ x, J x →ₗ[ℝ] F x, ∀ u x, P u x = q x (j u x)) ↔
       (∃ T : ∀ x, A x →ₗ[ℝ] F x, ∀ u x, P u x = T x (d x (j u x)))) := by sorry

end OMA.S_mo_349006
