import Mathlib
/-! # Internal hom as 2-Kan lift of pseudofunctor
https://mathoverflow.net/questions/308563

The proposed construction is not defined with the stated variance. We formalize its necessary assertion that postcomposing H with P gives a Cat-valued pseudofunctor on the same domain. Every arrow must therefore induce a functor between the indicated object values. This is asserted here for strict P already, a special case of pseudofunctors. A counterexample to this assertion disproves the construction as stated, before any Kan lift can be formed. -/
namespace OMA.S_mo_308563
open CategoryTheory
theorem main : ∀ (C : Type) [SmallCategory C] (P : Cᵒᵖ ⥤ Cat.{0,0})
    (H : Cᵒᵖ × C ⥤ C) (X Y : Cᵒᵖ × C),
    (X ⟶ Y) → Nonempty (P.obj (Opposite.op (H.obj X)) ⥤ P.obj (Opposite.op (H.obj Y))) := by sorry
end OMA.S_mo_308563
