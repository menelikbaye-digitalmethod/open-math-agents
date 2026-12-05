import OMAStatements.S_mo_364813
import Mathlib

open OMA.S_mo_364813 Representation TensorProduct
open scoped TensorProduct

namespace OMA.P_mo_364813

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private noncomputable def contract (q : W →ₗ[ℂ] ℂ) : V ⊗[ℂ] W →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map LinearMap.id q)

private theorem contract_tmul (q : W →ₗ[ℂ] ℂ) (v : V) (w : W) :
    contract q (v ⊗ₜ[ℂ] w) = q w • v := by
  simp [contract]

private theorem eq_zero_of_contract (z : V ⊗[ℂ] W)
    (h : ∀ q : W →ₗ[ℂ] ℂ, contract q z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ W
  apply (b.tensorProduct c).repr.injective
  apply Finsupp.ext
  rintro ⟨i, j⟩
  have hcoord : (b.tensorProduct c).coord (i, j) = (b.coord i).comp (contract (c.coord j)) := by
    apply TensorProduct.ext'
    intro v w
    simp [contract_tmul, Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      smul_eq_mul, mul_comm]
  change (b.tensorProduct c).coord (i, j) z = (b.tensorProduct c).coord (i, j) 0
  simp [hcoord, h]

private theorem contract_action {G H : Type*} [Group G] [Group H]
    (π : Representation ℂ G V) (τ : Representation ℂ H W) (g : G) (q : W →ₗ[ℂ] ℂ) :
    (contract q).comp (external π τ (g, 1)) = (π g).comp (contract q) := by
  apply TensorProduct.ext'
  intro v w
  simp [external, contract_tmul]

variable {G H V₁ W₁ V₂ W₂ : Type*} [Group G] [Group H]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₂] [Module ℂ W₂]

theorem external_eq_zero
    (ρ₁ : Representation ℂ G V₁) (π₁ : Representation ℂ G W₁)
    (ρ₂ : Representation ℂ H V₂) (π₂ : Representation ℂ H W₂)
    (h : ∀ f : IntertwiningMap ρ₁ π₁, f = 0)
    (f : IntertwiningMap (external ρ₁ ρ₂) (external π₁ π₂)) : f = 0 := by
  apply IntertwiningMap.ext
  apply TensorProduct.ext'
  intro v w
  change f (v ⊗ₜ[ℂ] w) = 0
  apply eq_zero_of_contract
  intro q
  let insert : V₁ →ₗ[ℂ] V₁ ⊗[ℂ] V₂ := (TensorProduct.mk ℂ V₁ V₂).flip w
  let F : IntertwiningMap ρ₁ π₁ :=
    { toLinearMap := (contract q).comp (f.toLinearMap.comp insert)
      isIntertwining' := by
        intro g
        ext x
        change contract q (f ((ρ₁ g x) ⊗ₜ[ℂ] w)) = π₁ g (contract q (f (x ⊗ₜ[ℂ] w)))
        have hf := IntertwiningMap.isIntertwining (external ρ₁ ρ₂) (external π₁ π₂)
          f (g, 1) (x ⊗ₜ[ℂ] w)
        have hx : external ρ₁ ρ₂ (g, 1) (x ⊗ₜ[ℂ] w) = (ρ₁ g x) ⊗ₜ[ℂ] w := by
          simp [external]
        rw [hx] at hf
        rw [hf]
        exact DFunLike.congr_fun (contract_action π₁ π₂ g q) _ }
  exact DFunLike.congr_fun (h F) v

end OMA.P_mo_364813

theorem OMA.solution : type_of% @OMA.S_mo_364813.main := by
  intro p dG dH _ G H V₁ W₁ V₂ W₂ _ _
    _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _
    ρ₁ π₁ ρ₂ π₂ _ _ _ _ _ h f
  exact OMA.P_mo_364813.external_eq_zero ρ₁ π₁ ρ₂ π₂ h f
