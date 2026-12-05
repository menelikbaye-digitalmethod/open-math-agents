import Mathlib

/-! # Is the right adjoint to presheaf direct image interesting?

Source: https://mathoverflow.net/questions/427298

The further right adjoint is precomposition by the opposite of the open-set
functor sending `U` to the complement of the closure of the image of `Uᶜ`.
-/

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_427298

universe u v w

theorem main : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y),
    ∃ R : Opens X ⥤ Opens Y,
      (∀ U : Opens X, (R.obj U : Set Y) = (closure (f '' (U : Set X)ᶜ))ᶜ) ∧
      ∀ (C : Type v) [Category.{w} C], Nonempty
        ((Functor.whiskeringLeft _ _ C).obj (Opens.map f).op ⊣
         (Functor.whiskeringLeft _ _ C).obj R.op) := by sorry

end OMA.S_mo_427298
