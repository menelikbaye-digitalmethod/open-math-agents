import Mathlib

/-!
# Is the category of cochain complexes with terms in an additive category a 2-category?

Source: https://mathoverflow.net/questions/424268
Credit: @marcusbuffett

With raw cochain homotopies as 2-cells, vertical composition by addition,
and ordinary whiskering by cochain maps, the two composites around a
horizontal square must coincide by interchange. This already fails
for complexes of abelian groups.
-/

open CategoryTheory

namespace OMA.S_mo_424268

theorem main : ¬ ∀ (A B C : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (f f' : A ⟶ B) (g g' : B ⟶ C)
    (α : Homotopy f f') (β : Homotopy g g'),
    (α.compRight g).trans (β.compLeft f') =
      (β.compLeft f).trans (α.compRight g') := by
  sorry

end OMA.S_mo_424268
