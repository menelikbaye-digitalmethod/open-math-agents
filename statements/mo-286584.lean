import Mathlib

/-!
A functor category on a small nonempty indexing category with values in a
Grothendieck abelian category has enough injectives. It has enough
projectives exactly when the target category does. This applies to a small
skeleton of the category of finite sets.

Source: https://mathoverflow.net/questions/286584
-/

namespace OMA.S_mo_286584

open CategoryTheory

universe w u v

theorem main : ∀ (J : Type w) [SmallCategory J] [Nonempty J]
    (D : Type u) [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D],
    EnoughInjectives (J ⥤ D) ∧ (EnoughProjectives (J ⥤ D) ↔ EnoughProjectives D) := by sorry

end OMA.S_mo_286584
