import Mathlib

/-!
# Is there a Rado category?

Source: https://mathoverflow.net/questions/144679

The Rado graph is universal (it contains every finite and every countable graph as an induced
subgraph) and homogeneous (every isomorphism between finite, resp. countable, induced subgraphs
extends to an automorphism of the whole graph). The question asks for a categorical analogue: is
there a category `C`, equivalent to a category with a countable class of morphisms, such that

1. (Universality) `C` contains, up to equivalence and as full subcategories, every (essentially)
   finite category and every category equivalent to a category with a countable class of
   morphisms;
2. (Homogeneity) every equivalence between finite/countable full subcategories of `C` extends to
   an autoequivalence of `C`?

`main` is the affirmative claim, exactly as asked: such a category `C` exists.

## Conventions and reading choices

* Categories are Mathlib categories (`CategoryTheory.Category`). The theorem is universe
  polymorphic: `C : Type u` has hom-universe `v`, and the categories `D` that must be contained in
  `C` live in arbitrary universes `u'`, `v'`.
* 'A countable class of morphisms': `CountableMorphisms D` says that the type of all triples
  `(X, Y, f : X ⟶ Y)` is countable. A finite category (finitely many objects and morphisms) has a
  countable class of morphisms, so the words '(essentially) finite' in the question are covered by
  the countable clause, and a separate finite clause would be redundant.
* 'Equivalent to a category with a countable class of morphisms': `EssentiallyCountable C`. The
  witness category is taken in `Type` with `Category.{0}`; this loses nothing, because a category
  with countably many morphisms has countably many objects (identity morphisms) and countable
  hom-sets, hence is isomorphic to a small category.
* '`C` contains `D` as a full subcategory, up to equivalence': there is a property `P` of the
  objects of `C` (an arbitrary `ObjectProperty C`, not necessarily closed under isomorphism) such
  that `D ≌ P.FullSubcategory`.
* 'Finite/countable full subcategories' in the homogeneity clause: the full subcategories
  `P.FullSubcategory` and `Q.FullSubcategory` both have a countable class of morphisms (finite
  ones are included).
* 'The equivalence `e : P.FullSubcategory ≌ Q.FullSubcategory` extends to an autoequivalence `E`
  of `C`': the setting is 2-categorical, so 'extends' means up to natural isomorphism, i.e.
  `P.ι ⋙ E.functor` and `e.functor ⋙ Q.ι` are naturally isomorphic as functors
  `P.FullSubcategory ⥤ C` (`P.ι` and `Q.ι` are the inclusions of the full subcategories).
-/

open CategoryTheory

namespace OMA.S_mo_144679

universe u v u' v'

/-- The class of morphisms of `C` is countable: the type of all triples `(X, Y, f : X ⟶ Y)`
is countable. -/
def CountableMorphisms (C : Type u) [Category.{v} C] : Prop :=
  Countable (Σ (X : C) (Y : C), (X ⟶ Y))

/-- `C` is equivalent to a category with a countable class of morphisms. -/
def EssentiallyCountable (C : Type u) [Category.{v} C] : Prop :=
  ∃ (D : Type) (_ : Category.{0} D), CountableMorphisms D ∧ Nonempty (C ≌ D)

/-- There is a 'Rado category': an essentially countable category `C` which is universal (every
essentially countable category is equivalent to a full subcategory of `C`) and homogeneous (every
equivalence between two countable full subcategories of `C` extends, up to natural isomorphism,
to an autoequivalence of `C`). -/
theorem main :
    ∃ (C : Type u) (_ : Category.{v} C),
      EssentiallyCountable C ∧
      (∀ (D : Type u') (_ : Category.{v'} D), EssentiallyCountable D →
        ∃ P : ObjectProperty C, Nonempty (D ≌ P.FullSubcategory)) ∧
      (∀ (P Q : ObjectProperty C),
        CountableMorphisms P.FullSubcategory → CountableMorphisms Q.FullSubcategory →
        ∀ e : P.FullSubcategory ≌ Q.FullSubcategory,
          ∃ E : C ≌ C, Nonempty (P.ι ⋙ E.functor ≅ e.functor ⋙ Q.ι)) := by
  sorry

end OMA.S_mo_144679
