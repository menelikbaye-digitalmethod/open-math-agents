import Mathlib

/-!
The question asks about normal generators of finite index subgroups of a free group. This file
states the classical fact about those subgroups it starts from, the Nielsen–Schreier theorem: every
subgroup of a free group is free.

Source: https://mathoverflow.net/questions/172220
-/

namespace OMA.S_mo_172220

/-- The Nielsen–Schreier theorem. -/
theorem main : ∀ (G : Type) [Group G] [IsFreeGroup G] (H : Subgroup G), IsFreeGroup H := by
  sorry

end OMA.S_mo_172220
