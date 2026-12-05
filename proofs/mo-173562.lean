import OMAStatements.S_mo_173562
import Mathlib
open CategoryTheory Limits
theorem OMA.solution : type_of% @OMA.S_mo_173562.main := by
  intro T A X Y φ _ h
  let f := (φ ≫ prod.fst).hom
  let g := Subfunctor.toRange f
  have hg (U) : IsIso (g.app U) := by
    apply (isIso_iff_bijective _).2
    constructor
    · intro a b e
      exact h U (congrArg Subtype.val e)
    · intro b
      obtain ⟨a, ha⟩ := b.property
      exact ⟨a, Subtype.ext ha⟩
  haveI : IsIso g := NatIso.isIso_of_isIso_app g
  have ha : TopCat.Presheaf.IsSheaf A.obj := A.property
  exact TopCat.Presheaf.isSheaf_of_iso (asIso g) ha
