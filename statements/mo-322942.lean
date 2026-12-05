import Mathlib

namespace OMA.S_mo_322942

open CategoryTheory CategoryTheory.Limits

/-- It is false in general, even when the target category `D` is abelian, that for a functor
`F : Cᵒᵖ ⥤ C ⥤ D` and a full subcategory `P.FullSubcategory ⊆ C` such that the coends of both
`F` and its restriction exist, the canonical induced morphism `coend (F|_{P}) ⟶ coend F` is a
monomorphism. -/
theorem main :
    ¬ (∀ (C : Type) [SmallCategory C] (P : ObjectProperty C)
        (D : Type 1) [Category.{0} D] [Abelian D]
        (F : Cᵒᵖ ⥤ C ⥤ D)
        [HasCoend F]
        [HasCoend (P.ι.op ⋙ F ⋙ (Functor.whiskeringLeft P.FullSubcategory C D).obj P.ι)],
        Mono (coend.desc
          (F := P.ι.op ⋙ F ⋙ (Functor.whiskeringLeft P.FullSubcategory C D).obj P.ι)
          (fun j : P.FullSubcategory => coend.ι F j.obj)
          (fun _ _ g => coend.condition F (P.ι.map g)))) := by
  sorry

end OMA.S_mo_322942
