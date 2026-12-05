import Mathlib

/-!
# Positive symmetric triangle functions with nonzero diagonal

The question asks about symmetric triangle-inequality functions that are
strictly positive even on the diagonal. For any pseudometric and c>0,
d(x,y)+c is such a function: it is positive, symmetric, obeys the
triangle inequality, and equals c on the diagonal. This gives a family of
examples, without making a claim about terminology.

Source: https://mathoverflow.net/questions/128985
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_128985

theorem main : ∀ (X : Type*) [PseudoMetricSpace X] (c : ℝ), 0 < c →
    (∀ x y : X, 0 < dist x y + c) ∧
    (∀ x y : X, dist x y + c = dist y x + c) ∧
    (∀ x y z : X, dist x z + c ≤ (dist x y + c) + (dist y z + c)) ∧
    (∀ x : X, dist x x + c = c) := by sorry

end OMA.S_mo_128985