import Mathlib

/-!
A cone from an object over the identity functor makes that object initial if its
restriction along some functor is a limit cone.

Source: https://mathoverflow.net/questions/97562
-/

namespace OMA.S_mo_97562

open CategoryTheory CategoryTheory.Limits
universe v w

theorem main : ∀ (C J : Type*) [Category.{v} C] [Category.{w} J]
    (c : Cone (𝟭 C)) (F : J ⥤ C), IsLimit (c.whisker F) → Nonempty (IsInitial c.pt) := by sorry

end OMA.S_mo_97562
