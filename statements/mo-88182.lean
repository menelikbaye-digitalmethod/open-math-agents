import Mathlib

namespace OMA.S_mo_88182

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped TensorProduct Pointwise

universe u

theorem main : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X),
    let A := X.presheaf.stalk x
    let B := Y.presheaf.stalk (f x)
    letI : Algebra B A := (f.stalkMap x).hom.toAlgebra
    let D := KaehlerDifferential B A
    let K := CommRingCat.of ((A ⧸ IsLocalRing.maximalIdeal A))
    let V := ModuleCat.of K ((A ⧸ IsLocalRing.maximalIdeal A) ⊗[A] D)
    Module.rank K ((moduleSpecΓFunctor (R := K)).obj (tilde (R := K) V)) =
      Module.rank K V ∧
    Nonempty ((((A ⧸ IsLocalRing.maximalIdeal A) ⊗[A] D)) ≃ₗ[A]
      (D ⧸ IsLocalRing.maximalIdeal A • (⊤ : Submodule A D))) := by
  sorry

end OMA.S_mo_88182
