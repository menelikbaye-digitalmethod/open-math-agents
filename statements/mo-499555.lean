import Mathlib

/-! # Left–right reversal in category theory
Source: https://mathoverflow.net/questions/499555
-/
namespace OMA.S_mo_499555

open CategoryTheory CategoryTheory.Limits

/-- Apply the diagram to the arrows into the terminal object. -/
def terminalCocone {C D : Type*} [Category C] [Category D]
    (t : C) (ht : IsTerminal t) (F : C ⥤ D) : Cocone F :=
  Cocone.mk (F.obj t)
    { app := fun X => F.map (ht.from X)
      naturality := by
        intro X Y f
        change F.map f ≫ F.map (ht.from Y) = F.map (ht.from X) ≫ 𝟙 _
        rw [← F.map_comp, Category.comp_id, ht.hom_ext (f ≫ ht.from Y) (ht.from X)] }

/-- The terminal point is final and evaluation there gives a colimit,
including for the identity diagram. -/
theorem main :
    ∀ {C D : Type*} [Category C] [Category D]
      (t : C) (ht : IsTerminal t) (F : C ⥤ D),
      (Functor.fromPUnit.{0} t).Final ∧ Nonempty (IsColimit (terminalCocone t ht F)) := by
  sorry

end OMA.S_mo_499555
