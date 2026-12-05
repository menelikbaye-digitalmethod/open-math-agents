import Mathlib
/-! # Induced functor on categories of modules
https://mathoverflow.net/questions/511022

The proposed lift specialized to the identity symmetric monoidal functor on abelian groups (viewed via the nerve).
-/
namespace OMA.S_mo_511022
open CategoryTheory
open scoped TensorProduct
open TensorProduct
theorem main : ∀ (A B : Type) [CommRing A] [CommRing B],
    (∃ e : ∀ (X : Type) [AddCommGroup X], (B ⊗[ℤ] X) ≃ₗ[ℤ] (A ⊗[ℤ] X),
      ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y] (f : X →ₗ[ℤ] Y) (t : B ⊗[ℤ] X),
        e Y (TensorProduct.map LinearMap.id f t) = TensorProduct.map LinearMap.id f (e X t)) →
    ∃ G : ModuleCat.{0} A ⥤ ModuleCat.{0} B,
      Nonempty ((G ⋙ forget₂ (ModuleCat B) AddCommGrpCat) ≅ forget₂ (ModuleCat A) AddCommGrpCat) := by sorry
end OMA.S_mo_511022
