import Mathlib

/-!
# Transport of fusion centralizers and their Weyl groups

Jason Semeraro, *Weights for ℓ-local compact groups*, Lemma 2.6.
https://arxiv.org/abs/2208.12762

Fusion morphisms are represented by their graphs, with source and
target recorded separately. Conjugating both coordinates transports
morphisms of the centralizer fusion system at s to those at φ(s),
and transports the corresponding Weyl stabilizers.
-/

namespace OMA.S_arxiv_2208_12762

abbrev FusionGraphs (S : Type) [Group S] :=
  Subgroup S → Subgroup S → Set (Subgroup (S × S))

def centralizerGraph {S : Type} [Group S] (F : FusionGraphs S) (s : S)
    (P Q : Subgroup S) (R : Subgroup (S × S)) : Prop :=
  R ∈ F P Q ∧
    ∃ E ∈ F (P ⊔ Subgroup.closure {s}) (Q ⊔ Subgroup.closure {s}),
      (s, s) ∈ E ∧ R = E ⊓ P.prod Q

def weylStabilizerGraph {S : Type} [Group S] (F : FusionGraphs S) (T : Subgroup S)
    (s : S) (R : Subgroup (S × S)) : Prop :=
  R ∈ F T T ∧ R.map (MonoidHom.snd S S) = T ∧ (s, s) ∈ R

theorem main : ∀ (S : Type) [Group S] (F : FusionGraphs S)
    (T : Subgroup S) (s : Subgroup.center S) (φ : MulAut S),
    φ.mapSubgroup T = T →
    (∀ (P Q : Subgroup S) (R : Subgroup (S × S)),
      (φ.prodCongr φ).mapSubgroup R ∈ F (φ.mapSubgroup P) (φ.mapSubgroup Q) ↔ R ∈ F P Q) →
    (∀ (P Q : Subgroup S) (R : Subgroup (S × S)),
      centralizerGraph F (φ s) (φ.mapSubgroup P) (φ.mapSubgroup Q)
        ((φ.prodCongr φ).mapSubgroup R) ↔ centralizerGraph F s P Q R) ∧
    (∀ R : Subgroup (S × S),
      weylStabilizerGraph F T (φ s) ((φ.prodCongr φ).mapSubgroup R) ↔
        weylStabilizerGraph F T s R) := by
  sorry

end OMA.S_arxiv_2208_12762
