import Mathlib

/-! # Adjunctions that are easier to prove in one direction
https://mathoverflow.net/questions/442137

Example: on powerset categories, substitution along any function has both an
existential and a universal image as adjoints. The hom-set characterization
reduces both constructions to elementary statements about quantifiers.
-/
namespace OMA.S_mo_442137
open CategoryTheory
universe u v
variable {A : Type u} {B : Type v}
def exImage (f : A → B) : Set A →o Set B where
  toFun s := f '' s
  monotone' := fun _ _ h => Set.image_mono h

def substSet (f : A → B) : Set B →o Set A where
  toFun s := f ⁻¹' s
  monotone' := fun _ _ h => Set.preimage_mono h

def allImage (f : A → B) : Set A →o Set B where
  toFun s := {b | ∀ a, f a = b → a ∈ s}
  monotone' := fun _ _ h _ hb a ha => h (hb a ha)

theorem main : ∀ (f : A → B),
    Nonempty ((exImage f).toFunctor ⊣ (substSet f).toFunctor) ∧
    Nonempty ((substSet f).toFunctor ⊣ (allImage f).toFunctor) := by sorry
end OMA.S_mo_442137
