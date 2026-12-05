import Mathlib

/-!
# Unitors and projections in cartesian category

Source: https://mathoverflow.net/questions/344767
Credit: @joaonevess

Question: Is it possible to have, for the same product and terminal object,
a different set of unitors (and, by analogy, associators)? Would it still be
called a cartesian monoidal category?

The question also asks about the first projection induced by a unitor:
But is this the same projection that defines the product?

Here the fixed product is the bifunctor X × Y, including its action on
morphisms. The original projections are the reference maps against which
the projections induced by the new unitors are compared. Mathlib's
CartesianMonoidalCategory requires those induced projections to be a product
cone. In particular its fst_def identifies fst with the composite of the
left whiskering of the map Y → 1 and the right unitor. Thus the two fst maps
in the existential claim compare the original π₁ and the new π′₁.
We compare morphisms by heterogeneous equality since their sources and
targets depend on the two presentations of the tensor bifunctor.

The thread's second answer points out the possible role of automorphisms.
It does not check the monoidal coherence laws. The proof supplies an example
with two choices of product cones in abelian groups, and proves in general
that any monoidal structure with the given tensor bifunctor and terminal
object is cartesian for its own induced projections. If the projections are
required to be the originally chosen ones, compatibility forces the unitors
to be the corresponding projections at the terminal object, and the
associator is determined by the product diagrams. The source gives no
numerical data to check.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace OMA.S_mo_344767

universe u v

def SameTensor {C : Type u} [Category.{v} C]
    (m n : MonoidalCategory C) : Prop :=
  @tensor C _ m = @tensor C _ n ∧ m.tensorUnit = n.tensorUnit

def CanChangeCoherence : Prop :=
  ∃ (C : Type 1) (cat : Category.{0} C)
    (m n : @CartesianMonoidalCategory C cat),
    SameTensor m.toMonoidalCategory n.toMonoidalCategory ∧
    (∃ X : C, ¬ HEq (m.toMonoidalCategory.leftUnitor X).hom
      (n.toMonoidalCategory.leftUnitor X).hom) ∧
    (∃ X : C, ¬ HEq (m.toMonoidalCategory.rightUnitor X).hom
      (n.toMonoidalCategory.rightUnitor X).hom) ∧
    (∃ X Y Z : C, ¬ HEq (m.toMonoidalCategory.associator X Y Z).hom
      (n.toMonoidalCategory.associator X Y Z).hom) ∧
    (∃ X Y : C, ¬ HEq (m.fst X Y) (n.fst X Y))

theorem main :
    CanChangeCoherence ∧
    ∀ (C : Type u) [Category.{v} C] (m : CartesianMonoidalCategory C)
      (n : MonoidalCategory C), SameTensor m.toMonoidalCategory n →
      ∃ k : CartesianMonoidalCategory C, k.toMonoidalCategory = n := by
  sorry

end OMA.S_mo_344767
