import Mathlib

/-!
# If there is a right calculus of fractions, L-local morphisms are pullback stable

Source: https://mathoverflow.net/questions/292555

Quoted ask: Let L : A ⇄ B : R be a reflection, so R is fully faithful. How can one
prove that, if the class of morphisms in A inverted by L has a right calculus of
fractions, then this class is pullback-stable, provided finite limits exist?

There are no further asks left out. The question had no accepted answer when read on
2026-11-29. Both the answer and the proof here are this submission's own and were not
taken from the source.

Credit: @Aryan-Poonacha
-/
namespace OMA.S_mo_292555

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

theorem main : ∀ {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
    [HasFiniteLimits A] (L : A ⥤ B) (R : B ⥤ A) [R.Full] [R.Faithful]
    (adj : L ⊣ R)
    [((MorphismProperty.isomorphisms B).inverseImage L).HasRightCalculusOfFractions]
    {X Y Z : A} (s : X ⟶ Z) (m : Y ⟶ Z),
      IsIso (L.map s) → IsIso (L.map (pullback.snd s m)) := by
  sorry

end OMA.S_mo_292555
