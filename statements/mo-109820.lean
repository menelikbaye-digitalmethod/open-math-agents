import Mathlib

/-! # A categorical framework for Freiman s-morphisms
https://mathoverflow.net/questions/109820 -/

namespace OMA.S_mo_109820

/-- A group equipped with a distinguished subset. -/
structure GroupSubset where
  ambient : Type
  group : Group ambient
  carrier : Set ambient

/-- Ordered product of a word, with `true` denoting exponent +1 and `false` exponent -1. -/
def word (A : GroupSubset) {s : ℕ} (sign : Fin s → Bool) (x : Fin s → A.carrier) : A.ambient :=
  letI := A.group
  (List.ofFn fun i => if sign i then (x i).val else (x i).val⁻¹).prod

/-- Preservation of all length-s relations with a common sign pattern. -/
def Preserves (s : ℕ) {A B : GroupSubset} (f : A.carrier → B.carrier) : Prop :=
  ∀ (sign : Fin s → Bool) (x y : Fin s → A.carrier),
    word A sign x = word A sign y → word B sign (f ∘ x) = word B sign (f ∘ y)

/-- For each length there is a category with exactly the Freiman maps as arrows,
with identities and composition acting as the ordinary operations on functions. -/
theorem main : ∀ s : ℕ, ∃ C : CategoryTheory.Category.{0} GroupSubset,
    ∃ e : ∀ A B : GroupSubset, C.Hom A B ≃ {f : A.carrier → B.carrier // Preserves s f},
      (∀ A, (e A A (C.id A)).val = id) ∧
      (∀ (A B D : GroupSubset) (f : C.Hom A B) (g : C.Hom B D),
        (e A D (C.comp f g)).val = (e B D g).val ∘ (e A B f).val) := by sorry

end OMA.S_mo_109820
