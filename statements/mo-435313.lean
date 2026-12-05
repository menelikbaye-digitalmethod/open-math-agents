import Mathlib

/-!
# A semialgebraic description of the ℓ^(3/2) circle

For p = 3 and n = 2 in the question, the dual exponent is 3/2. A point
(x,y) lies on the indicated sphere exactly when there are nonnegative u,v
with u² = |x|, v² = |y| and u³ + v³ = 1. The absolute-value equalities
can each be expressed by a finite disjunction of polynomial conditions.

Source: https://mathoverflow.net/questions/435313
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_435313

theorem main : ∀ x y : ℝ,
    Real.rpow |x| (3 / 2) + Real.rpow |y| (3 / 2) = 1 ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u ^ 2 = |x| ∧ v ^ 2 = |y| ∧ u ^ 3 + v ^ 3 = 1 := by sorry

end OMA.S_mo_435313