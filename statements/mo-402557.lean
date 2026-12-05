import Mathlib

/-!
# Axiomatizability of the image of a functor

Source: https://mathoverflow.net/questions/402557
Credit: @harryxo

Given an arbitrary functor between full subcategories of categories of models, with
elementary embeddings as morphisms, the question asks for a necessary and sufficient
condition for its object image to be axiomatizable within the target subcategory.

Formalization notes:
* `Models T D` has the nonempty models of `T` in `D` as objects, with all elementary
  embeddings between them as morphisms. The source and target have independent universes.
* The image is the range of the object map, as in the displayed equality in the question.
  A theory defines this range if its models among the objects of the target are that range.
* The criterion tests ultraproducts of the family of images of all source objects.
  It requires every target object elementarily equivalent to such a product to belong
  to the range. The ultraproduct itself may lie outside the target subcategory.
-/

open CategoryTheory FirstOrder FirstOrder.Language

namespace OMA.S_mo_402557

universe u v w u' v' w'

/-- The full subcategory on the specified class of models. -/
structure Models {L : FirstOrder.Language.{u, v}} (T : L.Theory)
    (C : Set (Theory.ModelType.{u, v, w} T)) where
  model : Theory.ModelType.{u, v, w} T
  mem_class : model ∈ C

instance {L : FirstOrder.Language.{u, v}} {T : L.Theory}
    {C : Set (Theory.ModelType.{u, v, w} T)} : Category.{w} (Models T C) where
  Hom M N := ElementaryEmbedding L M.model N.model
  id M := ElementaryEmbedding.refl L M.model
  comp f g := g.comp f
  id_comp f := ElementaryEmbedding.ext fun _ => rfl
  comp_id f := ElementaryEmbedding.ext fun _ => rfl
  assoc f g h := (ElementaryEmbedding.comp_assoc f g h).symm

theorem main :
    ∀ (σ : FirstOrder.Language.{u, v}) (τ : FirstOrder.Language.{u', v'})
    (S : σ.Theory) (T : τ.Theory)
    (C : Set (Theory.ModelType.{u, v, w} S))
    (D : Set (Theory.ModelType.{u', v', w'} T))
    (F : Models S C ⥤ Models T D),
    (∃ Γ : τ.Theory, Set.range F.obj = {M | (M.model : Type w') ⊨ Γ}) ↔
    ∀ (U : Ultrafilter (Models S C)) (M : Models T D),
      (Filter.Product (U : Filter (Models S C))
        (fun A => ((F.obj A).model : Type w'))) ≅[τ] (M.model : Type w') →
      M ∈ Set.range F.obj := by
  sorry

end OMA.S_mo_402557
