import Mathlib

/-!
# Group scheme counterexample

Source: https://mathoverflow.net/questions/142920

The question asks for a finite group scheme over a base scheme whose complement of
a point is still a group scheme over that base but fails to be affine over it.

Formalization notes

* Group schemes over `S` are group objects in the category `Over S` of schemes over
  `S`. Finiteness and affineness refer to the respective structure morphisms.
* The group homomorphism `i` is required to be an open immersion with underlying
  image the complement of the singleton `{g}`. This identifies the smaller scheme
  with the open subscheme obtained by removing that point, with inherited operations.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_142920

theorem main :
    ∃ (S : Scheme) (G H : Grp (Over S)) (g : G.X.left) (i : H ⟶ G),
      IsFinite G.X.hom ∧
        IsOpenImmersion i.hom.hom.left ∧
        Set.range i.hom.hom.left = ({g} : Set G.X.left)ᶜ ∧
        ¬ IsAffineHom H.X.hom := by
  sorry

end OMA.S_mo_142920
