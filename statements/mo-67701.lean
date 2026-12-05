import Mathlib

/-! # A Yoneda interpretation of Riesz representation
https://mathoverflow.net/questions/67701

Use the covariant representable at the scalar object of the category of Hilbert spaces. It represents the continuous dual transported by adjoints. The universal element is the identity functional on the scalars.
-/
namespace OMA.S_mo_67701
open CategoryTheory ContinuousLinearMap

structure Hilb where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [ip : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]
instance (H : Hilb) : NormedAddCommGroup H.carrier := H.normed
instance (H : Hilb) : InnerProductSpace ℂ H.carrier := H.ip
instance (H : Hilb) : CompleteSpace H.carrier := H.complete

instance : Category Hilb where
  Hom H K := H.carrier →L[ℂ] K.carrier
  id H := ContinuousLinearMap.id ℂ H.carrier
  comp f g := g.comp f

noncomputable def scalar : Hilb := ⟨ℂ⟩
noncomputable def dual : Hilb ⥤ Type where
  obj H := StrongDual ℂ H.carrier
  map f := TypeCat.ofHom (fun l => l.comp (adjoint f))
  map_id H := by ext l x; change l ((adjoint (ContinuousLinearMap.id ℂ H.carrier)) x) = l x; rw [adjoint_id]; rfl
  map_comp f g := by ext l x; change l (adjoint (g.comp f) x) = l (adjoint f (adjoint g x)); rw [adjoint_comp]; rfl

theorem main : ∃ e : coyoneda.obj (Opposite.op scalar) ≅ dual,
    coyonedaEquiv e.hom = ContinuousLinearMap.id ℂ ℂ ∧
    ∀ H : Hilb, Function.Bijective (fun p : ℂ →L[ℂ] H.carrier => p 1) ∧
      ∃ R : H.carrier ≃ₗᵢ⋆[ℂ] StrongDual ℂ H.carrier,
        (∀ x y, R x y = inner ℂ x y) ∧
        (∀ p : scalar ⟶ H, e.hom.app H p = R ((show ℂ →L[ℂ] H.carrier from p) 1)) := by sorry
end OMA.S_mo_67701
