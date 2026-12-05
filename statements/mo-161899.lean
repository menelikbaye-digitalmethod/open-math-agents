import Mathlib

/-!
# A question about braiding represented as pseudofunctors

Source: https://mathoverflow.net/questions/161899 (Buschi Sergio, 30 March 2014)
Credit: @sobrien032

Question: "We have that if `c` is a braiding on `C` then its also a pseudo-symmetry.
I ask: Is the converse true?"

`main` states the affirmative answer: every pseudo-symmetry's own tensor comparisons
are the braiding of a braided monoidal structure on the given monoidal category.

`C` is an arbitrary Mathlib monoidal category, with independent object and morphism
universes. Its tensor-dual is `Cᴹᵒᵖ`, which reverses tensor order on objects and morphisms,
uses the inverse associator on the reversed triple, and exchanges the left and right unitors.

A pseudo-symmetry is a Mathlib strong monoidal functor `Q : Cᴹᵒᵖ ⥤ C` with
`Q.obj X = X.unmop` for every object. As specified in the question, identity is required
on objects. The strong monoidal structure supplies the unit isomorphism and its coherence.
We read the displayed associativity equation as the standard strong monoidal functor axiom,
with the associativity constraints of source and target. In particular, the second path as
printed needs the final target reassociation to compare it to the first path.

`comparison` gives the question's `c_{X,Y}` by taking the inverse of Mathlib's tensorator
at the source pair `(mop Y, mop X)` and identifying the objects at both ends by the
object identity of `Q`. `BraidedCategory C` supplies naturality and both hexagons for
that same family of isomorphisms, using the original monoidal structure.

The forward implication is background for the question. The postscript's discussion of
free bicategory coherence is explanatory and adds no condition to the converse.
-/

namespace OMA.S_mo_161899

open CategoryTheory MonoidalCategory MonoidalOpposite

universe v u

/-- The tensor comparison in the direction and order used in the question. -/
def comparison {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (Q : Cᴹᵒᵖ ⥤ C) [Q.Monoidal] (obj_eq : ∀ X, Q.obj X = X.unmop)
    (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  (eqToIso (obj_eq (mop Y ⊗ mop X)).symm) ≪≫
    (Functor.Monoidal.μIso Q (mop Y) (mop X)).symm ≪≫
    (eqToIso (congrArg₂ (fun A B : C => A ⊗ B) (obj_eq (mop Y)) (obj_eq (mop X))))

/-- Every objectwise identity strong monoidal functor from the tensor-dual gives a braiding. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (Q : Cᴹᵒᵖ ⥤ C) [Q.Monoidal] (obj_eq : ∀ X, Q.obj X = X.unmop),
    ∃ B : BraidedCategory C, ∀ X Y : C, B.braiding X Y = comparison Q obj_eq X Y := by
  sorry

end OMA.S_mo_161899
