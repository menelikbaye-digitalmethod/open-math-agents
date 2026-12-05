import Mathlib

/-! # Faithful earths of categories

Source: https://mathoverflow.net/questions/270904

The existence conjecture (Q1). Small sets are taken in universe `u`.
-/
namespace OMA.S_mo_270904
open CategoryTheory
universe u

theorem main : ∃ (C : Type) (_ : Category.{u+1} C),
    ¬ LocallySmall.{u} C ∧ ∃ F : C ⥤ Type u, F.ReflectsIsomorphisms := by sorry

end OMA.S_mo_270904
