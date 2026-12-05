import Mathlib

/-!
# (2,1)-limits vs 2-limits of categories

Source: https://mathoverflow.net/questions/466452 (Gabriel, 5 March 2024).

The question asks whether `(2,1)`-limits and `(2,1)`-colimits in the 2-category of categories
coincide with the respective limits and colimits in the 1-category `Cat`.

We formalize the negative answer for both limits (pullbacks) and colimits (coequalizers):
1. There exists a cospan `X ⟶ Z ⟵ Y` in `Cat` and a pseudo-pullback cone `(W, π₁, π₂, comm)`
   that does not factor (even up to natural isomorphism) through any 1-categorical pullback
   `PullbackCone` (`IsLimit cone`).
2. There exists a parallel pair `f, g : X ⟶ Y` in `Cat` and a pseudo-coequalizer cocone
   `(W, q, comm)` that does not factor (up to natural isomorphism and 2-cell coherence) through
   any 1-categorical coequalizer `Cofork` (`IsColimit cocone`).
-/

namespace OMA.S_mo_466452

open CategoryTheory CategoryTheory.Limits

/-- A pseudo-pullback cone `(W, π₁, π₂, comm)` over a cospan `F : X ⟶ Z`, `G : Y ⟶ Z` in
`Cat`, and what it means for it to factor through a 1-categorical pullback cone `cone`. -/
def PseudoPullbackFactors {X Y Z : Cat.{0, 0}} {F : X ⟶ Z} {G : Y ⟶ Z}
    (cone : PullbackCone F G) (W : Cat.{0, 0}) (π₁ : W ⟶ X) (π₂ : W ⟶ Y)
    (comm : (π₁ ≫ F).toFunctor ≅ (π₂ ≫ G).toFunctor) : Prop :=
  ∃ (lift : W ⟶ cone.pt)
    (isoFst : (lift ≫ cone.fst).toFunctor ≅ π₁.toFunctor)
    (isoSnd : (lift ≫ cone.snd).toFunctor ≅ π₂.toFunctor),
    ∀ w : W,
      F.toFunctor.map (isoFst.hom.app w) ≫ comm.hom.app w =
        eqToHom (congrArg (fun k : W ⟶ Z => k.toFunctor.obj w)
          (show (lift ≫ cone.fst) ≫ F = (lift ≫ cone.snd) ≫ G by
            rw [Category.assoc, cone.condition, ← Category.assoc])) ≫
          G.toFunctor.map (isoSnd.hom.app w)

/-- What it means for a pseudo-coequalizer cocone `(W, q, comm)` over `f, g : X ⟶ Y` in `Cat`
to factor through a 1-categorical coequalizer cocone `cocone : Cofork f g`. -/
def PseudoCoequalizerFactors {X Y : Cat.{0, 0}} {f g : X ⟶ Y}
    (cocone : Cofork f g) (W : Cat.{0, 0}) (q : Y ⟶ W)
    (comm : (f ≫ q).toFunctor ≅ (g ≫ q).toFunctor) : Prop :=
  ∃ (desc : cocone.pt ⟶ W)
    (iso : (cocone.π ≫ desc).toFunctor ≅ q.toFunctor),
    ∀ x : X,
      iso.inv.app (f.toFunctor.obj x) ≫
        eqToHom (congrArg (fun k : X ⟶ W => k.toFunctor.obj x)
          (show f ≫ cocone.π ≫ desc = g ≫ cocone.π ≫ desc by
            rw [← Category.assoc, cocone.condition, Category.assoc])) ≫
        iso.hom.app (g.toFunctor.obj x) = comm.hom.app x

theorem main :
    (∃ (X Y Z : Cat.{0, 0}) (F : X ⟶ Z) (G : Y ⟶ Z)
      (W : Cat.{0, 0}) (π₁ : W ⟶ X) (π₂ : W ⟶ Y)
      (comm : (π₁ ≫ F).toFunctor ≅ (π₂ ≫ G).toFunctor),
      ∀ (cone : PullbackCone F G), IsLimit cone →
        ¬ PseudoPullbackFactors cone W π₁ π₂ comm) ∧
    (∃ (X Y : Cat.{0, 0}) (f g : X ⟶ Y)
      (W : Cat.{0, 0}) (q : Y ⟶ W)
      (comm : (f ≫ q).toFunctor ≅ (g ≫ q).toFunctor),
      ∀ (cocone : Cofork f g), IsColimit cocone →
        ¬ PseudoCoequalizerFactors cocone W q comm) := by
  sorry

end OMA.S_mo_466452
