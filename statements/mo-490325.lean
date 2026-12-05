import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid

/-!
# Does the Duskin nerve commute with functor categories?

Source: https://mathoverflow.net/questions/490325
Credit: @Andyi955

Let `C` and `D` be `(2, 1)`-categories (locally groupoidal bicategories). Does there exist an
isomorphism of simplicial sets
`Fun(N^D(C), N^D(D)) ≅ N^D(Fun_ULax(C, D))`,
where `N^D` is the Duskin nerve, `Fun(-, -)` is the internal hom in `SSet`, and `Fun_ULax(C, D)`
is the `(2, 1)`-category of strictly unitary lax functors `C → D`, strong transformations, and
modifications?

Formalization notes:
* Small `(2, 1)`-categories are represented by `C : Type` with `[Bicategory.{0, 0} C]` and
  `[Bicategory.IsLocallyGroupoid C]`.
* The Duskin nerve `duskinNerve B : SSet.{0}` has `n`-simplices given by strictly unitary lax
  functors `LocallyDiscrete (Fin (n + 1)) → B`, following Kerodon Tag 009T / 00AU.
* Since `D` is locally groupoidal, every strictly unitary lax functor `C → D` canonically
  promotes to a pseudofunctor via `Pseudofunctor.mkOfLax'`, and `FunULax C D` is the induced
  bicategory of strictly unitary lax functors with strong transformations and modifications.
* The internal hom of simplicial sets is `(ihom (duskinNerve C)).obj (duskinNerve D)`.
-/

namespace OMA.S_mo_490325

open CategoryTheory Bicategory Opposite Simplicial
open scoped MonoidalCategory Pseudofunctor.StrongTrans

/-- Promote a morphism in `SimplexCategory` to a strictly unitary lax functor between the
corresponding locally discrete bicategories. -/
def simplexToULax {m n : SimplexCategory} (f : m ⟶ n) :
    StrictlyUnitaryLaxFunctor
      (LocallyDiscrete (Fin (m.len + 1))) (LocallyDiscrete (Fin (n.len + 1))) :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun x => LocallyDiscrete.mk (f.toOrderHom x.as)
      map := fun g => Discrete.mk (homOfLE (f.toOrderHom.monotone (leOfHom g.as)))
      map_id := fun _ => rfl
      map₂ := fun η => eqToHom (by
        obtain rfl := LocallyDiscrete.eq_of_hom η
        rfl)
      map₂_id := fun _ => Subsingleton.elim _ _
      map₂_comp := fun _ _ => Subsingleton.elim _ _
      mapComp := fun _ _ => 𝟙 _
      mapComp_naturality_left := by intro _ _ _ _ _ _ _; exact Subsingleton.elim _ _
      mapComp_naturality_right := by intro _ _ _ _ _ _ _; exact Subsingleton.elim _ _
      map₂_leftUnitor := fun _ => Subsingleton.elim _ _
      map₂_rightUnitor := fun _ => Subsingleton.elim _ _
      map₂_associator := fun _ _ _ => Subsingleton.elim _ _ }

/-- The Duskin nerve of a small bicategory `B`, whose `n`-simplices are strictly unitary lax
functors from the locally discrete bicategory `Fin (n + 1)` to `B`. -/
def duskinNerve (B : Type) [Bicategory.{0, 0} B] : SSet.{0} where
  obj k := StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin (k.unop.len + 1))) B
  map f := TypeCat.ofHom fun F => (simplexToULax f.unop).comp F
  map_id k := by
    ext F
    change (simplexToULax (𝟙 k.unop)).comp F = F
    have hid : simplexToULax (𝟙 k.unop) =
        StrictlyUnitaryLaxFunctor.id (LocallyDiscrete (Fin (k.unop.len + 1))) := by
      refine StrictlyUnitaryLaxFunctor.ext rfl ?_ ?_ ?_ ?_
      · apply heq_of_eq
        funext _ _ _
        exact Discrete.ext (Subsingleton.elim _ _)
      all_goals
        apply heq_of_eq
        funext
        exact Subsingleton.elim _ _
    rw [hid, StrictlyUnitaryLaxFunctor.id_comp]
  map_comp f g := by
    ext F
    change (simplexToULax (g.unop ≫ f.unop)).comp F =
      (simplexToULax g.unop).comp ((simplexToULax f.unop).comp F)
    have hcomp : simplexToULax (g.unop ≫ f.unop) =
        (simplexToULax g.unop).comp (simplexToULax f.unop) := by
      refine StrictlyUnitaryLaxFunctor.ext rfl ?_ ?_ ?_ ?_
      · apply heq_of_eq
        funext _ _ _
        exact Discrete.ext (Subsingleton.elim _ _)
      all_goals
        apply heq_of_eq
        funext
        exact Subsingleton.elim _ _
    rw [hcomp, StrictlyUnitaryLaxFunctor.comp_assoc]

/-- Every strictly unitary lax functor into a `(2, 1)`-category promotes canonically to a
pseudofunctor, because all `2`-morphisms in the target are invertible. -/
noncomputable def ulaxToPseudofunctor
    {C : Type} [Bicategory.{0, 0} C]
    {D : Type} [Bicategory.{0, 0} D] [Bicategory.IsLocallyGroupoid D]
    (F : StrictlyUnitaryLaxFunctor C D) : C ⥤ᵖ D :=
  Pseudofunctor.mkOfLax' F.toLaxFunctor

/-- The functor `(2, 1)`-category `Fun_ULax(C, D)` of strictly unitary lax functors `C → D`,
strong transformations, and modifications. -/
noncomputable abbrev FunULax
    (C : Type) [Bicategory.{0, 0} C]
    (D : Type) [Bicategory.{0, 0} D] [Bicategory.IsLocallyGroupoid D] : Type :=
  Bicategory.InducedBicategory (C ⥤ᵖ D) (ulaxToPseudofunctor (C := C) (D := D))

/-- Does the Duskin nerve commute with functor `(2, 1)`-categories up to isomorphism of
simplicial sets? -/
theorem main :
    ∀ (C : Type) [Bicategory.{0, 0} C] [Bicategory.IsLocallyGroupoid C]
      (D : Type) [Bicategory.{0, 0} D] [Bicategory.IsLocallyGroupoid D],
      Nonempty ((ihom (duskinNerve C)).obj (duskinNerve D) ≅
        duskinNerve (FunULax C D)) := by
  sorry

end OMA.S_mo_490325
