import Mathlib

/-!
# Kan extension of conservative functors

Source: https://mathoverflow.net/questions/277774
Credit: @Aryan-Poonacha

The source: suppose the right Kan extension `Ran_F G` of a conservative functor along a
conservative functor exists, the common domain not necessarily small. Is it conservative?

Conventions taken here (the standard reading):
* conservative means reflecting isomorphisms (`Functor.ReflectsIsomorphisms`);
* for functors `F : A ⥤ C` (extended) and `G : A ⥤ B` (extended along), the right Kan extension
  exists when some `R : B ⥤ C` with `ε : G ⋙ R ⟶ F` is a right Kan extension, that is, `(R, ε)`
  is terminal among such pairs; `Ran` is then `R` up to isomorphism, and conservativity does not
  depend on the choice;
* no size conditions: the categories have arbitrary universe levels.
-/

namespace OMA.S_mo_277774

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- A right Kan extension of a conservative functor along a conservative functor is
conservative. -/
theorem main :
    ∀ (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]
      (C : Type u₃) [Category.{v₃} C] (F : A ⥤ C) (G : A ⥤ B) (R : B ⥤ C) (ε : G ⋙ R ⟶ F),
      R.IsRightKanExtension ε → F.ReflectsIsomorphisms → G.ReflectsIsomorphisms →
        R.ReflectsIsomorphisms := by
  sorry

end OMA.S_mo_277774
