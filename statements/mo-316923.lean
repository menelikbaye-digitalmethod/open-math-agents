import Mathlib
/-! # Serre's representability argument for the dualizing module
https://mathoverflow.net/questions/316923

Exactness on a presentation by a cokernel is left exactness on the opposite category. An ind-object is a filtered colimit of Yoneda representables.
-/
namespace OMA.S_mo_316923
open CategoryTheory CategoryTheory.Limits
universe u
theorem main : ∀ (C : Type u) [SmallCategory C] [Abelian C] [∀ X : C, IsNoetherianObject X] (T : Cᵒᵖ ⥤ AddCommGrpCat.{u}) [T.Additive] [PreservesFiniteLimits T], IsIndObject (T ⋙ forget AddCommGrpCat) := by sorry
end OMA.S_mo_316923
