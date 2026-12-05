import Mathlib

open CategoryTheory CategoryTheory.Idempotents

universe u v w

namespace OMA.S_mo_441614

/-- Both the category of set-valued presheaves and the Karoubi envelope have
splittings of every idempotent. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C],
      IsIdempotentComplete (Cᵒᵖ ⥤ Type w) ∧ IsIdempotentComplete (Karoubi C) := by
  sorry

end OMA.S_mo_441614
