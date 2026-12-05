import Mathlib

/-!
# Is $\operatorname{Fun}^\text{small}(\operatorname{Fun}(C,\mathsf{Set}),\mathsf{Set})$ total when $C$ is small?

Source: https://mathoverflow.net/questions/391676 (Tim Campion, 1 May 2021)
Credit: @sobrien032

Question: Is this category total (https://ncatlab.org/nlab/show/total+category)? Is it cototal?

`main` states the affirmative answer to both questions for every small category.

Conventions:
* Universe `u` contains the sets, the objects and morphisms of the small input category,
  and the objects and morphisms of each indexing category for a small colimit.
  The empty input category is included.
* `SmallSetValued` expresses that the functor is a colimit of a small diagram of
  covariant representables. `SmallFunctors` is the full subcategory on those functors.
* `IsTotal` asks for local smallness at the set universe and a left adjoint to the
  Yoneda embedding into all presheaves valued in that universe. Mathlib's `shrinkYoneda`
  chooses small models for the hom sets. Cototality means totality of the opposite category.
* Completeness and cocompleteness are background. The generator and cowellpoweredness
  discussion suggests possible approaches to the two questions. The final description in
  terms of `P(L(C))` rewrites the same category.
-/

namespace OMA.S_mo_391676

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- A small colimit of covariant representables. -/
def SmallSetValued {A : Type v} [Category.{u} A] (F : A ⥤ Type u) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (D : J ⥤ Aᵒᵖ)
    (c : Cocone (D ⋙ coyoneda)), c.pt = F ∧ Nonempty (IsColimit c)

/-- The full category of small functors from `A` to sets. -/
abbrev SmallFunctors (A : Type v) [Category.{u} A] :=
  ObjectProperty.FullSubcategory (SmallSetValued (A := A))

/-- Totality relative to the set universe `u`. -/
def IsTotal (E : Type v) [Category.{w} E] : Prop :=
  ∃ h : LocallySmall.{u} E,
    letI := h
    (shrinkYoneda.{u} (C := E)).IsRightAdjoint

theorem main : ∀ (C : Type u) [SmallCategory C],
    IsTotal.{u} (SmallFunctors (C ⥤ Type u)) ∧
    IsTotal.{u} (SmallFunctors (C ⥤ Type u))ᵒᵖ := by
  sorry

end OMA.S_mo_391676
