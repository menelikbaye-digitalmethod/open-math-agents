import Mathlib

/-! # Does Stokes theorem have anything to do with adjoint functors?
https://mathoverflow.net/questions/403602

Evaluation, the tensor-Hom adjunct of the identity, is dinatural. On affine
one-chains in the line, integration of the exterior derivative of a zero-form
actually gives the transpose of the boundary applied to its integration cochain.
-/
namespace OMA.S_mo_403602
open scoped TensorProduct
variable {R : Type*} [CommRing R]
noncomputable def ev (X : Type*) [AddCommGroup X] [Module R X] :
    (Module.Dual R X ⊗[R] X) →ₗ[R] R := TensorProduct.lift LinearMap.id
abbrev C₀ := ℝ →₀ ℝ
abbrev C₁ := (ℝ × ℝ) →₀ ℝ
noncomputable def bd : C₁ →ₗ[ℝ] C₀ := Finsupp.linearCombination ℝ
  (fun p => Finsupp.single p.2 1 - Finsupp.single p.1 1)
noncomputable def I₀ (f : ℝ → ℝ) : Module.Dual ℝ C₀ := Finsupp.linearCombination ℝ f
noncomputable def I₁ (g : ℝ → ℝ) : Module.Dual ℝ C₁ := Finsupp.linearCombination ℝ
  (fun p => ∫ x in p.1..p.2, g x)

theorem main : (∀ (C B : Type*) [AddCommGroup C] [AddCommGroup B] [Module R C] [Module R B]
    (b : C →ₗ[R] B), (ev B).comp (TensorProduct.map LinearMap.id b) =
      (ev C).comp (TensorProduct.map b.dualMap LinearMap.id)) ∧
    (∀ (f g : ℝ → ℝ), (∀ x, HasDerivAt f (g x) x) → Continuous g →
      I₁ g = bd.dualMap (I₀ f)) := by sorry
end OMA.S_mo_403602
