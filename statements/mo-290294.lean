import Mathlib

/-! # Log₂ of set functors
https://mathoverflow.net/questions/290294 -/

namespace OMA.S_mo_290294

open CategoryTheory

universe u

/-- The covariant powerset functor, acting by direct image. -/
def powerset : Type u ⥤ Type u where
  obj X := Set X
  map f := ↾fun A => (fun x => f x) '' A
  map_id X := by ext A x; simp
  map_comp f g := by ext A x; simp [Set.image_image]

/-- A covariant powerset functor cannot have a morphism with a two-element fiber. -/
theorem main : ∀ (T G : Type u ⥤ Type u), (T ≅ G ⋙ powerset) →
    ∀ {X Y : Type u} (f : X ⟶ Y) (a b : T.obj X), a ≠ b →
    T.map f a = T.map f b →
    ∃ c : T.obj X, c ≠ a ∧ c ≠ b ∧ T.map f c = T.map f a := by sorry

end OMA.S_mo_290294
