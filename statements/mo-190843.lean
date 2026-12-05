import Mathlib
/-! # Surjectivity of multiplication maps with respect to pullback
https://mathoverflow.net/questions/190843

Section-ring formulation: take `A` and `B` to be the section rings of the bundle
and its pullback, `r` the pullback homomorphism, and `V,W` and `V₂,W₂` the
pieces in degrees one and two. The criterion is surjectivity of restriction in
degree two only (quadratic normality for a projective embedding).
-/
namespace OMA.S_mo_190843
open scoped TensorProduct
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
noncomputable def sectionMul (V D : Submodule k A) (h : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ D) :
    V ⊗[k] V →ₗ[k] D := TensorProduct.lift
  (LinearMap.mk₂ k (fun a b => (⟨a.val*b.val,h _ a.property _ b.property⟩ : D))
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [smul_mul_assoc])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_smul_comm]))
theorem main : ∀ {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (V V₂ : Submodule k A) (W W₂ : Submodule k B)
    (hV : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ V₂) (hW : ∀ a ∈ W, ∀ b ∈ W, a*b ∈ W₂)
    (r : A →ₐ[k] B), V.map r.toLinearMap ≤ W → V₂.map r.toLinearMap = W₂ →
    Function.Surjective (sectionMul V V₂ hV) → Function.Surjective (sectionMul W W₂ hW) := by sorry
end OMA.S_mo_190843
