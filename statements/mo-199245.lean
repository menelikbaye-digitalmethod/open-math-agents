import Mathlib

/-!
# Fixed points of a polynomial map of the complex plane

For the corrected map f(x,y) = (y² - 2, xy - 2) in the question, the
period-one points are exactly (2,2) and (-1,-1). This determines the fixed
points; it does not claim a bound for points of higher periods.

Source: https://mathoverflow.net/questions/199245
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_199245

theorem main : ∀ x y : ℂ, (y ^ 2 - 2 = x ∧ x * y - 2 = y) ↔
    (x = 2 ∧ y = 2) ∨ (x = -1 ∧ y = -1) := by sorry

end OMA.S_mo_199245