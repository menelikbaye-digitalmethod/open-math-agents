import Mathlib

/-!
# Functors with adjoints

Source: https://mathoverflow.net/questions/374445

The question asks for a faithful, non-full functor between abelian categories with both a left
and a right adjoint, outside the examples induced by a ring extension. The author clarifies
in the comments that they want an example involving a category that is not a module category.

## Formalization notes

* A module category is a category equivalent to the category of all left modules over a
  unital ring. The statement requires at least one of the two abelian categories to have
  no such equivalence. This excludes the restriction and tensor functors mentioned by the
  author, including their presentations under equivalent categories.
* The source mentions quasi-coherent sheaves as a possible construction of an example.
-/

open CategoryTheory

namespace OMA.S_mo_374445

universe u v w z

/-- Whether a category is equivalent to the category of modules over some ring. -/
def IsModuleCategory (C : Type 1) [Category.{0} C] : Prop :=
  ∃ (R : Type u) (_ : Ring R), Nonempty (C ≌ ModuleCat.{v} R)

theorem main :
    ∃ (C D : Type 1) (_ : Category.{0} C) (_ : Category.{0} D)
      (_ : Abelian C) (_ : Abelian D) (F : C ⥤ D),
      F.Faithful ∧ ¬ F.Full ∧ F.IsRightAdjoint ∧ F.IsLeftAdjoint ∧
        ¬ (IsModuleCategory.{u, v} C ∧ IsModuleCategory.{w, z} D) := by
  sorry

end OMA.S_mo_374445
