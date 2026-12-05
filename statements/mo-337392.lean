import Mathlib

/-!
# The compactness theorem of first-order logic

The question studies the weak compactness theorem for the infinitary languages `L_κ` and its link with
weakly compact cardinals. Formalized here: the first-order case `κ = ω`: a first-order theory is
satisfiable exactly when every finite subset of it is.

Source: https://mathoverflow.net/questions/337392
-/

namespace OMA.S_mo_337392

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory), T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  sorry

end OMA.S_mo_337392
