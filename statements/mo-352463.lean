import Mathlib

/-!
# The Octahedral Axiom in group theory

Source: https://mathoverflow.net/questions/352463
Credit: @yhay81

The question recalls two results about groups: the third isomorphism theorem, and an exercise
the asker assigned: if `X ◁ Z` and `Y ◁ Z` with `X ∩ Y = 1`, then `(Z/X)/Y ≅ (Z/Y)/X`. It then
asks, vaguely, for a general context explaining why the two look alike (for example the
octahedral axiom).

Stated here is the exercise. As a comment on the question points out, `Y` is not literally a
subgroup of `Z/X`; it is identified with its image `XY/X` under `Z → Z/X` (an isomorphic copy,
since `X ∩ Y = 1`), and likewise `X` with `XY/Y` in `Z/Y`. So the claim is
`(Z/X)/(XY/X) ≅ (Z/Y)/(XY/Y)`, with the images written as `Subgroup.map`. The request for a
general context is not stated.
-/

namespace OMA.S_mo_352463

theorem main :
    ∀ (Z : Type) [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal], X ⊓ Y = ⊥ →
      Nonempty ((Z ⧸ X) ⧸ Y.map (QuotientGroup.mk' X) ≃* (Z ⧸ Y) ⧸ X.map (QuotientGroup.mk' Y)) := by
  sorry

end OMA.S_mo_352463
