import Mathlib

/-!
# The compactness theorem of first-order logic

The question asks whether the completeness of first-order logic can be proved by forcing. Formalized here:
its companion, the compactness theorem: a first-order theory is satisfiable exactly when every finite
subset of it is.

Source: https://mathoverflow.net/questions/116686
-/

namespace OMA.S_mo_116686

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory), T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  sorry

end OMA.S_mo_116686
