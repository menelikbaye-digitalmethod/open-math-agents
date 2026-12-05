import Mathlib

/-!
# When the internal-hom comparison is a monomorphism

Source: https://mathoverflow.net/questions/268602
Credit: @harryxo

For a monoidal functor between left-closed monoidal categories, the question asks
for sufficient conditions under which the comparison from the image of an
internal hom to the internal hom of the images is a monomorphism.

Formalization notes:
* `MonoidalClosed` provides the internal hom right adjoint to left tensoring.
  The comparison is the curry of evaluation after applying the tensorator
  and the functor.
* The proposed sufficient conditions are that the target unit separates
  morphisms, the functor is faithful, and every global point of an object
  in the image lifts to a global point in the source via the unit comparison.
  These conditions capture the motivating forgetful functor to sets for a
  Cartesian closed category of spaces with the usual global points.
* A disproof would exhibit a functor satisfying these conditions for which
  one of the comparison maps fails to be a monomorphism.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal

namespace OMA.S_mo_268602

universe uC uD vC vD

/-- The canonical comparison obtained from the tensorator and evaluation. -/
noncomputable def comparison {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    F.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (F.obj Y) :=
  MonoidalClosed.curry (μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y))

theorem main : ∀ {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] [F.Faithful],
      IsSeparator (𝟙_ D) →
      (∀ A : C, Function.Surjective (fun p : 𝟙_ C ⟶ A => ε F ≫ F.map p)) →
      ∀ X Y : C, Mono (comparison F X Y) := by
  sorry

end OMA.S_mo_268602
