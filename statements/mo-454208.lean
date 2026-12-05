import Mathlib

/-! # When can we lift transitivity of an action from geometric points to a flat cover?
https://mathoverflow.net/questions/454208

A sufficient condition is flatness of the action-pair map. The argument works
for any invariant family of transformations, without using the group laws.
-/
namespace OMA.S_mo_454208
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def pairMap {S G X : Scheme} (q : G ⟶ S) (p : X ⟶ S)
    (a : pullback q p ⟶ X) (ha : a ≫ p = pullback.snd q p ≫ p) :
    pullback q p ⟶ pullback p p := pullback.lift a (pullback.snd q p) ha

theorem main : ∀ {S G X : Scheme} (q : G ⟶ S) (p : X ⟶ S) [Smooth p]
    (a : pullback q p ⟶ X) (ha : a ≫ p = pullback.snd q p ≫ p),
    Flat (pairMap q p a ha) →
    (∀ (K : Type) [Field K] [IsAlgClosed K] (x y : Spec (CommRingCat.of K) ⟶ X),
      x ≫ p = y ≫ p → ∃ (g : Spec (CommRingCat.of K) ⟶ G) (h : g ≫ q = y ≫ p),
        pullback.lift g y h ≫ a = x) →
    ∀ (T : Scheme) (x y : T ⟶ X), x ≫ p = y ≫ p →
      ∃ (U : Scheme) (f : U ⟶ T), Flat f ∧ Surjective f ∧
        ∃ (g : U ⟶ G) (h : g ≫ q = (f ≫ y) ≫ p),
          pullback.lift g (f ≫ y) h ≫ a = f ≫ x := by sorry
end OMA.S_mo_454208
