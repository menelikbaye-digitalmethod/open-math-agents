import Mathlib

/-!
The question asks which limits distribute over which colimits in the category of sets. The
classical commutation result it builds on is stated here: in the category of types, filtered colimits
commute with finite limits, that is, the canonical map colim_K lim_J F → lim_J colim_K F is an
isomorphism.

Source: https://mathoverflow.net/questions/383232
-/

namespace OMA.S_mo_383232

open CategoryTheory CategoryTheory.Limits

/-- Filtered colimits commute with finite limits in Type. -/
theorem main : ∀ (J K : Type) [SmallCategory J] [SmallCategory K] [FinCategory J] [IsFiltered K]
    (F : J × K ⥤ Type), IsIso (colimitLimitToLimitColimit F) := by
  sorry

end OMA.S_mo_383232
