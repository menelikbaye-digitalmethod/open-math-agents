import Mathlib

/-!
The question asks how the Yoneda lemma looks from the point of view of categories as partial
semigroups. This file states its main consequence, that the Yoneda embedding of a category C into
presheaves on C is full and faithful.

Source: https://mathoverflow.net/questions/394998
-/

namespace OMA.S_mo_394998

open CategoryTheory

/-- The Yoneda embedding is full and faithful. -/
theorem main : ∀ (C : Type) [Category.{0} C], (yoneda (C := C)).Full ∧ (yoneda (C := C)).Faithful := by
  sorry

end OMA.S_mo_394998
