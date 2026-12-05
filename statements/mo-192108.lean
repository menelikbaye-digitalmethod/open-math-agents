import Mathlib

/-!
# Projective dimension of ring over its center

Source: https://mathoverflow.net/questions/192108
Credit: @marcusbuffett
-/

namespace OMA.S_mo_192108

open scoped BigOperators

open CategoryTheory

/-- A sufficient condition for finite projective dimension over the center is
that the center be a principal ideal domain and the ring be finite as a module
over its center. In that case the dimension is at most one. -/
theorem main : ∀ (A : Type*) [Ring A], Subring.center A ≠ ⊤ →
    ∀ [IsDomain (Subring.center A)] [IsPrincipalIdealRing (Subring.center A)]
    [Module.Finite (Subring.center A) A],
    projectiveDimension (ModuleCat.of (Subring.center A) A) ≤ 1 := by
  sorry

end OMA.S_mo_192108
