import Mathlib
/-! # Can cofibrant replacements of k-linear categories in dg-cat be found k-linear?
https://mathoverflow.net/questions/86665

We give a counterexample over ℤ, in lifting-obstruction form. For a surjective
ring map p : S → R there is a one-object dg-category (Koszul-type resolution)
with endomorphism complex ker(p) ↪ S in degrees -1,0. Multiplication is ring
multiplication and the bimodule actions, with square-zero degree -1 part.
Its projection to R[0] is a trivial fibration (surjective on objects and
degreewise surjective quasi-isomorphism). For degree-zero sources, a lift
against this projection is precisely a linear functor to the one-object
category S commuting with p. We exhibit a target R[0] for which EVERY
quasi-equivalence from a degree-zero category fails this lifting test.
-/
namespace OMA.S_mo_86665
open CategoryTheory
/-- A ℤ-linear functor to a one-object ring category, in hom coordinates. -/
structure ToRing (C : Type) [Category.{0} C] [Preadditive C] (R : Type) [Ring R] where
  map : ∀ X Y : C, (X ⟶ Y) →+ R
  unit : ∀ X, map X X (𝟙 X) = 1
  comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), map X Z (f ≫ g) = map Y Z g * map X Y f

theorem main : ∃ (R S : Type) (_ : Ring R) (_ : Ring S) (p : S →+* R), Function.Surjective p ∧
  ∀ (C : Type) [Category.{0} C] [Preadditive C] [Nonempty C] (F : ToRing C R),
    (∀ X Y, Function.Bijective (F.map X Y)) →
    ¬ ∃ G : ToRing C S, ∀ X Y f, p (G.map X Y f) = F.map X Y f := by sorry
end OMA.S_mo_86665
