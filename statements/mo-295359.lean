import Mathlib
/-! # Connections in terms of tangent categories?
https://mathoverflow.net/questions/295359

We use the split additive coordinates on first principal parts, with the second diagonal action as the module action. -/
namespace OMA.S_mo_295359
open TensorProduct
noncomputable section
variable (k A M : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
abbrev Forms := TensorProduct A M (KaehlerDifferential k A)
def Jet := M × Forms k A M deriving AddCommGroup
instance act : SMul A (Jet k A M) := ⟨fun a p => (a • p.1, a • p.2 + p.1 ⊗ₜ[A] KaehlerDifferential.D k A a)⟩
instance jetModule : Module A (Jet k A M) := by
  apply Module.ofMinimalAxioms
  · intro a x y
    apply Prod.ext
    · exact smul_add _ _ _
    · change a • (x.2 + y.2) + (x.1 + y.1) ⊗ₜ[A] _ = (a • x.2 + _) + (a • y.2 + _)
      simp only [smul_add, add_tmul]; abel
  · intro a b x
    apply Prod.ext
    · exact add_smul _ _ _
    · change (a+b) • x.2 + x.1 ⊗ₜ[A] (KaehlerDifferential.D k A (a+b)) = (a • x.2 + _) + (b • x.2 + _)
      simp only [add_smul, map_add, tmul_add]; abel
  · intro a b x
    apply Prod.ext
    · exact mul_smul _ _ _
    · change (a*b) • x.2 + x.1 ⊗ₜ[A] (KaehlerDifferential.D k A (a*b)) = a • (b • x.2 + x.1 ⊗ₜ[A] _) + (b • x.1) ⊗ₜ[A] _
      simp only [mul_smul, Derivation.leibniz, tmul_add, tmul_smul, smul_add, smul_tmul']; abel
  · intro x
    apply Prod.ext
    · exact one_smul _ _
    · change (1:A) • x.2 + x.1 ⊗ₜ[A] KaehlerDifferential.D k A 1 = x.2
      simp
variable [Module k M] [IsScalarTower k A M]
abbrev Conn := {d : M →ₗ[k] Forms k A M // ∀ a : A, ∀ x : M, d (a • x) = a • d x + x ⊗ₜ[A] KaehlerDifferential.D k A a}
abbrev Split := {s : M →ₗ[A] Jet k A M // ∀ x, (s x).1 = x}
theorem main : ∃ e : Conn k A M ≃ Split k A M, ∀ d x, ((e d).1 x).2 = d.1 x := by sorry
end
end OMA.S_mo_295359
