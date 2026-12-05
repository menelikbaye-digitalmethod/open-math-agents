import Mathlib

/-!
# Interlocking weak and orthogonal factorization systems on posets

Source: https://mathoverflow.net/questions/369270
Credit: @harryxo

Tim Campion asks in Question 1 for additional examples of categories with three classes
of maps `L`, `M`, and `R` such that `(L, M)` is a weak factorization system and
`(M, R)` is an orthogonal factorization system.

Formalization notes:
* The additional example is `PartOrd`, the category of partially ordered sets and
  monotone maps. The middle class consists of the maps surjective on elements.
* The left class consists of maps with the left lifting property against the middle
  class. The right class consists of order embeddings, characterized among monotone
  maps by reflection of the order.
* The second pair is presented as a weak factorization system in which every
  commutative square with the specified left and right maps has a unique diagonal.
-/

namespace OMA.S_mo_369270

open CategoryTheory

universe u

/-- Monotone maps surjective on elements. -/
def surjections : MorphismProperty PartOrd.{u} :=
  fun _ _ f => Function.Surjective f

/-- Monotone maps that reflect the order. -/
def orderEmbeddings : MorphismProperty PartOrd.{u} :=
  fun _ _ f => ∀ ⦃x y⦄, f x ≤ f y → x ≤ y

theorem main :
    MorphismProperty.IsWeakFactorizationSystem surjections.{u}.llp surjections.{u} ∧
    MorphismProperty.IsWeakFactorizationSystem surjections.{u} orderEmbeddings.{u} ∧
    ∀ {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y},
      surjections e → orderEmbeddings m →
      ∀ {f : A ⟶ X} {g : B ⟶ Y}, CommSq f e m g →
        ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  sorry

end OMA.S_mo_369270
