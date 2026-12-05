import Mathlib

/-!
# A category whose connected components give a coend

Source: https://mathoverflow.net/questions/282403
Credit: @harryxo

Adrian Clough asks for a category constructed from a set-valued bifunctor whose
set of connected components gives its coend. This formalizes the source's
request for an alternative to its proposed category of elements.

Formalization notes:
* A functor from the product of the opposite category and the category to sets
  is written in curried form as `Jᵒᵖ ⥤ J ⥤ Type (max w u)`.
* For every arrow `f : i ⟶ j`, the coend diagram has the span from
  `F(j,i)` to `F(i,i)` and `F(j,j)`. Its category of elements has an
  object for every diagonal element and an object for each element at the
  apex of one of these spans. The latter maps to the two diagonal objects
  it identifies in the coend.
* `main` asserts that the connected components of this category are in
  bijection with the coend, compatibly with the inclusions of the diagonal sets.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_282403

universe u v w

variable {J : Type u} [Category.{v} J]

/-- The diagram of diagonal terms and dinaturality relations of the coend. -/
abbrev diagram (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :=
  (multispanIndexCoend F).multispan

/-- The object representing an element of a diagonal term. -/
def diagonal (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) (j : J)
    (x : (F.obj (op j)).obj j) : (diagram F).Elements :=
  (diagram F).elementsMk (.right j) x

theorem main : ∀ (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)),
    ∃ e : CategoryTheory.ConnectedComponents (diagram F).Elements ≃ Types.coend F,
      ∀ (j : J) (x : (F.obj (op j)).obj j),
        e (CategoryTheory.ConnectedComponents.mk (diagonal F j x)) = Types.coend.ι F j x := by
  sorry

end OMA.S_mo_282403
