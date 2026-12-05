import Mathlib

/-! # Calculating the intersection of the saturations of a decreasing sequence of morphisms
https://mathoverflow.net/questions/301710

A general usable answer is obtained from the localization universal property.  Form
`W_inf` by testing an arrow against every functor that inverts one of the given
stages.  The theorem proves both that this test class is exactly the intersection
and that it is saturated, so it can itself be used as a generating class.
This is the ordinary-category localization formulation of the same construction
in the homotopy category of an infinity-category.
-/
namespace OMA.S_mo_301710
open CategoryTheory
universe u

def sat {C : Type u} [Category.{u} C] (V : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f => IsIso (V.Q.map f)

/-- The explicit test class associated to the supplied stages. -/
def W_inf {C : Type u} [Category.{u} C] (W : ℕ → MorphismProperty C) : MorphismProperty C :=
  fun _ _ f => ∀ (D : Type u) [Category.{u} D] (F : C ⥤ D),
    (∃ n, (W n).IsInvertedBy F) → IsIso (F.map f)

theorem main : ∀ {C : Type u} [Category.{u} C] (W : ℕ → MorphismProperty C), Antitone W →
    W_inf W = (⨅ n, sat (W n)) ∧ sat (W_inf W) = (⨅ n, sat (W n)) := by sorry
end OMA.S_mo_301710
