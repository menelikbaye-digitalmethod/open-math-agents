import Mathlib

/-!
# A proper dense full subcategory of measurable spaces

Source: https://mathoverflow.net/questions/394372
Credit: @harryxo

The question asks for a simply parametrized proper dense full subcategory of
ordinary measurable spaces. Take the full subcategory on the subspaces of
products of discrete two-point spaces, together with the indiscrete two-point
space, closed under measurable isomorphism.

Formalization notes
* The parameters are an index type and a subset of its Boolean product.
  The subset inherits the product σ-algebra, with no measurability restriction
  on the subset. The indiscrete object has the bottom σ-algebra.
* A measurable equivalence models an isomorphism of ordinary measurable
  spaces. The class specifies the objects of a full subcategory.
* The one-point space is included, and the indiscrete three-point space
  witnesses properness. The final conjunct states the source's detection
  criterion for density, with all measurable maps from the chosen objects.
-/

namespace OMA.S_mo_394372

universe u

def IsTestSpace (A : Type u) [m : MeasurableSpace A] : Prop :=
  Nonempty (@MeasurableEquiv A (ULift.{u} Bool) m ⊥) ∨
    ∃ (I : Type u) (S : Set (I → Bool)), Nonempty (A ≃ᵐ S)

theorem main :
    IsTestSpace PUnit.{u + 1} ∧
    ¬ @IsTestSpace (ULift.{u} (Fin 3)) ⊥ ∧
    ∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y),
      Measurable f ↔
        ∀ (A : Type u) [MeasurableSpace A], IsTestSpace A →
          ∀ a : A → X, Measurable a → Measurable (f ∘ a) := by
  sorry

end OMA.S_mo_394372
