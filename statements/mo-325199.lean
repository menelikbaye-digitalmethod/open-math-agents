import Mathlib

/-!
# Convex functions which are nonconstant on every segment

Source: https://mathoverflow.net/questions/325199

The question asks for a characterization of nonnegative, lower semicontinuous
convex functions that are nonconstant on every nontrivial segment, in terms of
their level sets and extreme points.

Formalization notes:
* EuclideanSpace ℝ (Fin n) models the source's ℝⁿ. The function is real-valued
  and the separate nonnegativity hypothesis specifies the range [0,∞).
* Nontrivial segments have distinct endpoints. Constancy on a segment means
  that every point on it has the value at its left endpoint.
* The equivalent condition is that every point at level c is an extreme point
  of the sublevel set at c, for each real c.
-/

open Set

namespace OMA.S_mo_325199

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    ConvexOn ℝ univ f → LowerSemicontinuous f → (∀ x, 0 ≤ f x) →
    ((∀ x y, x ≠ y → ¬ (∀ z ∈ segment ℝ x y, f z = f x)) ↔
      ∀ c : ℝ, {x | f x = c} ⊆ extremePoints ℝ {x | f x ≤ c}) := by
  sorry

end OMA.S_mo_325199
