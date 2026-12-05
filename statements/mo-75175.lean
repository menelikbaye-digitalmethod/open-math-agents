import Mathlib

/-!
# Show that duality functor is anti-monoidal

Source: https://mathoverflow.net/questions/75175
Credit: @Aryan-Poonacha

The question: let C be a right rigid (not strict) monoidal category with associativity constraint Φ,
and let J_{U,V} : U* ⊗ V* → (V ⊗ U)* be the canonical isomorphism. Show that ((-)*, J) is an
anti-monoidal functor, that is, for all objects U, V, W,
  J_{U,W⊗V} ∘ (U* ⊗ J_{V,W}) ∘ Φ_{U*,V*,W*} = Φ*_{W,V,U} ∘ J_{V⊗U,W} ∘ (J_{U,V} ⊗ W*).

Formalization notes:
* The question does not fix the side conventions; I take those of the accepted answer: the dual
  U* comes with ev_U : U ⊗ U* → 1 and db_U : 1 → U* ⊗ U satisfying the two triangle identities.
  In Mathlib this is the left dual `ᘁU`: `ExactPairing (ᘁU) U` has evaluation
  `ε_ (ᘁU) U : U ⊗ ᘁU ⟶ 𝟙_ C` and coevaluation `η_ (ᘁU) U : 𝟙_ C ⟶ ᘁU ⊗ U`. So the
  question's right rigid category (every object has such a dual) is Mathlib's
  `LeftRigidCategory`; only the name of the side differs.
* The canonical J_{U,V} is, as in the accepted answer, the unique morphism with
  ev_{V⊗U} ∘ (V ⊗ U ⊗ J_{U,V}) = ev_V ∘ (V ⊗ ev_U ⊗ V*), written below with the associators
  and the left unitor made explicit (the first hypothesis of `main`). The theorem is stated for
  every family `J` with this property; uniqueness makes this the canonical one.
* Φ*_{W,V,U} is the dual (transpose) of the associator, Mathlib's `leftAdjointMate`.
* Composition is written in diagrammatic order (`f ≫ g` is g ∘ f).
-/

namespace OMA.S_mo_75175

open CategoryTheory MonoidalCategory

universe v u

theorem main :
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
      (J : ∀ X Y : C, (ᘁX : C) ⊗ (ᘁY : C) ⟶ (ᘁ(Y ⊗ X) : C)),
      (∀ X Y : C,
        (Y ⊗ X) ◁ J X Y ≫ ε_ (ᘁ(Y ⊗ X) : C) (Y ⊗ X) =
          (α_ Y X ((ᘁX : C) ⊗ (ᘁY : C))).hom ≫ Y ◁ (α_ X (ᘁX : C) (ᘁY : C)).inv ≫
            Y ◁ (ε_ (ᘁX : C) X ▷ (ᘁY : C)) ≫ Y ◁ (λ_ (ᘁY : C)).hom ≫ ε_ (ᘁY : C) Y) →
      ∀ U V W : C,
        (α_ (ᘁU : C) (ᘁV : C) (ᘁW : C)).hom ≫ (ᘁU : C) ◁ J V W ≫ J U (W ⊗ V) =
          J U V ▷ (ᘁW : C) ≫ J (V ⊗ U) W ≫ leftAdjointMate (α_ W V U).hom := by
  sorry

end OMA.S_mo_75175
