import Mathlib

/-! Source: https://mathoverflow.net/questions/352607 -/

namespace OMA.S_mo_352607

open CategoryTheory CategoryTheory.Limits Opposite

/-- In a nonempty indexing category where each pair of objects are retracts of a common object, every class in every abelian-group-valued coend has a representative in one diagonal summand. -/
theorem main : ∀ (J : Type*) [Category J] [Nonempty J],
  (∀ i j : J, ∃ k : J,
    (∃ (s : i ⟶ k) (r : k ⟶ i), s ≫ r = 𝟙 i) ∧
    (∃ (s : j ⟶ k) (r : k ⟶ j), s ≫ r = 𝟙 j)) →
  ∀ (F : Jᵒᵖ ⥤ J ⥤ AddCommGrpCat) [HasCoend F],
    ∀ x : ↥(coend F), ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = x := by sorry

end OMA.S_mo_352607
