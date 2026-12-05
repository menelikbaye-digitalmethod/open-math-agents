import Mathlib

/-!
# Bimodules with basepoints

Source: https://mathoverflow.net/questions/377322
Credit: @marcusbuffett

An R-bimodule with a chosen element commuting with R is a pointed
bimodule, with the point specified by a map from the regular bimodule R.
The correspondence sends a bimodule map to its value at 1 and sends a
central element m to the map r ↦ r • m.
-/

namespace OMA.S_mo_377322

open MulOpposite

/-- Maps from the regular bimodule, with its left and right multiplication. -/
def RegularBimoduleMaps (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] :=
  {f : R →+ M // (∀ a b, f (a * b) = a • f b) ∧
    (∀ a b, f (a * b) = op b • f a)}

/-- The possible points of a pointed bimodule. -/
def CentralPoints (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] :=
  {m : M // ∀ r : R, r • m = op r • m}

theorem main :
  ∀ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M],
    ∃ e : RegularBimoduleMaps R M ≃ CentralPoints R M,
      ∀ f : RegularBimoduleMaps R M, (e f).1 = f.1 1 := by
  sorry

end OMA.S_mo_377322
