import Mathlib

/-!
Source: https://mathoverflow.net/questions/233164
Credit: @joaonevess

“Let C be a Grothendieck category and T a Serre subcategory of C. Let T̃ be
the full subcategory of C consisting of all direct limits of objects in T.
Is T̃ a Serre subcategory of C?”

Grothendieck category means Grothendieck abelian category. A full
subcategory is specified by its object property, and a Serre subcategory
contains zero and is closed under subobjects, quotients, and extensions.
Direct limits are small filtered colimits. Membership in the closure
means admitting a colimit presentation all of whose objects lie in T.
Hom sets and diagrams are small, with the category of objects in the
next universe as in the category of small modules.

The score-2 answer gives the square-zero extension counterexample. We
take the field with two elements and the countable direct sum of copies
of that field as the square-zero ideal. Over this field, finite
dimensional modules are exactly modules with finite underlying sets.
We exhibit the ideal as the filtered colimit of its finite support
truncations. The quotient is itself finite. The regular module cannot
be such a colimit because a stage mapping an element to the ring identity
would contain an injective copy of the infinite ring.
-/

open CategoryTheory Limits

universe u v

namespace OMA.S_mo_233164

def directLimitClosure {C : Type u} [Category.{v} C] (P : ObjectProperty C) :
    ObjectProperty C :=
  fun X => ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J),
    Nonempty (P.ColimitOfShape J X)

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Abelian C] [IsGrothendieckAbelian.{0} C]
      (T : ObjectProperty C), T.IsSerreClass → (directLimitClosure T).IsSerreClass := by
  sorry

end OMA.S_mo_233164
