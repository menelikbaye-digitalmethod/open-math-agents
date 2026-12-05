import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# MO 366542: a quantitative Cauchy–Schwarz remainder in Hilbert spaces

Source: https://mathoverflow.net/questions/366542
Credit: @Jerry1-cell

The source asks for strengthened Cauchy–Schwarz inequalities valid in infinite-dimensional
Hilbert spaces, including L². It asks for examples rather than prescribing one formula.
This proposed answer is the classical orthogonal-projection remainder identity: for y ≠ 0,

  |⟪y,x⟫|² + ‖⟪y,x⟫ y - ⟪y,y⟫ x‖² / ‖y‖² = ‖y‖² ‖x‖².

The explicit second term is nonnegative, and it is strictly positive exactly when x is not
a scalar multiple of y. Thus it quantifies the improvement over the usual upper bound.
The statement covers real and complex Hilbert spaces without a dimension restriction.

This is a formalization of a known projection identity, not a claim of a new mathematical
inequality. It is one proposed affirmative answer to the open-ended source question;
faithfulness of this choice of answer requires the statement review.
-/

namespace OMA.S_mo_366542

theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (x y : E), y ≠ 0 →
    let gap := ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2
    ‖inner 𝕜 y x‖ ^ 2 + gap = ‖y‖ ^ 2 * ‖x‖ ^ 2 ∧
      0 ≤ gap ∧ (0 < gap ↔ ¬ ∃ c : 𝕜, x = c • y) := by
  sorry

end OMA.S_mo_366542
