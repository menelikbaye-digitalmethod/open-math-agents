import Mathlib

/-!
# Quasi-split pre-congruences in enriched categories

MathOverflow 415336 asks about Wolff's Corollary 2.9(ii). In a closed symmetric
monoidal base with coequalizers, the corollary claims that for a pair of enriched
functors fixing the common object set, a right inverse of the first functor
suffices for the homwise coequalizers to carry an enriched category structure
making the projections into an enriched functor.
https://mathoverflow.net/questions/415336
-/

namespace OMA.S_mo_415336

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {V : Type 1} [Category.{0} V] [MonoidalCategory V] {O : Type}

def PreservesEnrichment (A B : EnrichedCategory V O)
    (f : ∀ X Y, A.Hom X Y ⟶ B.Hom X Y) : Prop :=
  (∀ X, A.id X ≫ f X X = B.id X) ∧
    ∀ X Y Z, A.comp X Y Z ≫ f X Z = (f X Y ⊗ₘ f Y Z) ≫ B.comp X Y Z

def IsCoequalizer {U W Q : V} (f g : U ⟶ W) (q : W ⟶ Q) : Prop :=
  f ≫ q = g ≫ q ∧
    ∀ (Z : V) (k : W ⟶ Z), f ≫ k = g ≫ k → ∃! l : Q ⟶ Z, q ≫ l = k

theorem main :
    ∀ (V : Type 1) [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V]
      [MonoidalClosed V] [HasCoequalizers V] (O : Type)
      (A B : EnrichedCategory V O)
      (f g : ∀ X Y, A.Hom X Y ⟶ B.Hom X Y)
      (h : ∀ X Y, B.Hom X Y ⟶ A.Hom X Y),
      PreservesEnrichment A B f → PreservesEnrichment A B g →
      PreservesEnrichment B A h → (∀ X Y, h X Y ≫ f X Y = 𝟙 _) →
      ∀ (Q : O → O → V) (q : ∀ X Y, B.Hom X Y ⟶ Q X Y),
        (∀ X Y, IsCoequalizer (f X Y) (g X Y) (q X Y)) →
        ∃ (E : EnrichedCategory V O) (e : E.Hom = Q),
          PreservesEnrichment B E (fun X Y => q X Y ≫ eqToHom (congrFun (congrFun e X) Y).symm) := by
  sorry

end OMA.S_mo_415336
