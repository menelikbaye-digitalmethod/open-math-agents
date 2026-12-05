import Mathlib

/-! Source: https://mathoverflow.net/questions/271281 -/

namespace OMA.S_mo_271281

open Set TopologicalSpace Topology

/-- The domain of a local homeomorphism to a Noetherian space is Noetherian exactly when it is compact. -/
theorem main : ∀ (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] [NoetherianSpace B]
    (f : A → B), IsLocalHomeomorph f → (NoetherianSpace A ↔ IsCompact (univ : Set A)) := by sorry

end OMA.S_mo_271281
