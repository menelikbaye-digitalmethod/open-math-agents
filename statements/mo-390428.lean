import Mathlib

/-!
# Freeness of the ground monoid action at a morphism

Source: https://mathoverflow.net/questions/390428

The question asks for sufficient conditions under which an endomorphism of the
tensor unit that fixes a morphism under the right unitor action is the identity.
The edit seeks an analogue of a scalar fixing a nonzero vector over a field.

Formalization notes:
* The action is the composite of the inverse right unitor at the source, the
  tensor of the morphism and the scalar, and the right unitor at the target.
* The sufficient condition in `main` is that some point of the source, a
  morphism from the tensor unit, has monic composite with the given morphism.
  Over a field, a vector with nonzero image gives such a point via the linear
  map sending the scalar one to that vector.
* The conclusion concerns the chosen morphism. A disproof would exhibit a
  nonidentity scalar fixing a morphism that satisfies the monic composite condition.
-/

namespace OMA.S_mo_390428

open CategoryTheory MonoidalCategory

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    {X Y : C} (f : X ⟶ Y),
    (∃ i : 𝟙_ C ⟶ X, Mono (i ≫ f)) →
    ∀ (a : 𝟙_ C ⟶ 𝟙_ C),
    (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom = f → a = 𝟙 (𝟙_ C) := by
  sorry

end OMA.S_mo_390428
