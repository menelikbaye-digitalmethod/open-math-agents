import Mathlib

/-! Source: https://mathoverflow.net/questions/417553 -/

namespace OMA.S_mo_417553

open CategoryTheory

universe v u

/-- Union and intersection of fully faithful subobjects via replete full subcategories. -/
theorem main : ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ C) (G : B ⥤ C) [F.Full] [F.Faithful] [G.Full] [G.Faithful],
    let U := F.essImage ⊔ G.essImage
    let I := F.essImage ⊓ G.essImage
    F.toEssImage.IsEquivalence ∧ G.toEssImage.IsEquivalence ∧
    U.IsClosedUnderIsomorphisms ∧ I.IsClosedUnderIsomorphisms ∧
    (∀ (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms],
      (Nonempty (Σ H : U.FullSubcategory ⥤ P.FullSubcategory, H ⋙ P.ι ≅ U.ι) ↔
        (Nonempty (Σ H : A ⥤ P.FullSubcategory, H ⋙ P.ι ≅ F) ∧
         Nonempty (Σ H : B ⥤ P.FullSubcategory, H ⋙ P.ι ≅ G)))) ∧
    (∀ P : ObjectProperty C, P ≤ I ↔ P ≤ F.essImage ∧ P ≤ G.essImage) := by sorry

end OMA.S_mo_417553
