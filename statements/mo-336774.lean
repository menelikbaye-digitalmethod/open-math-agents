import Mathlib

/-!
# Minkowski functionals in infinite dimensions

Source: https://mathoverflow.net/questions/336774
Credit: @marcusbuffett

A bounded open convex neighborhood of zero in a real normed space
has a continuous, positive-definite, possibly asymmetric Minkowski
functional whose open unit ball is the original set. The space may
be infinite-dimensional.
-/

open Set

namespace OMA.S_mo_336774

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : Set E), IsOpen U → (0 : E) ∈ U → Convex ℝ U → Bornology.IsBounded U →
      Continuous (gauge U) ∧
      (∀ x : E, 0 ≤ gauge U x ∧ (gauge U x = 0 ↔ x = 0)) ∧
      (∀ (r : ℝ) (x : E), 0 ≤ r → gauge U (r • x) = r * gauge U x) ∧
      (∀ x y : E, gauge U (x + y) ≤ gauge U x + gauge U y) ∧
      {x : E | gauge U x < 1} = U := by
  sorry

end OMA.S_mo_336774
