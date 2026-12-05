import Mathlib

/-! Source: https://mathoverflow.net/questions/71789 -/

namespace OMA.S_mo_71789

open CategoryTheory Limits Filter

/-- No T₁ topology on the objects of the category of abelian groups
makes the object-net of every direct sequence converge to its colimit.
The transition maps, which the object-net forgets, matter. -/
theorem main :
    ∀ (T : TopologicalSpace AddCommGrpCat.{0}) [@T1Space _ T],
      ¬ ∀ (F : ℕ ⥤ AddCommGrpCat.{0}) (c : Cocone F), IsColimit c →
        @Tendsto _ _ (fun n => F.obj n) atTop (@nhds _ T c.pt) := by sorry

end OMA.S_mo_71789
