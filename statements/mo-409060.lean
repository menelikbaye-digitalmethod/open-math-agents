import Mathlib

/-!
# Internal groups in Set and ordinary groups

Source: https://mathoverflow.net/questions/409060
Credit: @marcusbuffett

The equivalence sends an internal group to the ordinary group on its
underlying set, compatibly with both forgetful functors to sets.
The identification of the multiplication domain with ordered pairs
uses the specified Cartesian product in the category of sets.
-/

open CategoryTheory

universe u

namespace OMA.S_mo_409060

theorem main :
    Nonempty (Σ e : Grp (Type u) ≌ GrpCat.{u},
      e.functor ⋙ forget GrpCat.{u} ≅ Grp.forget (Type u)) := by
  sorry

end OMA.S_mo_409060
