import Mathlib

/-!
The two-point case of MO 248557, in every metric space: the minimum objective is min(a,b) times the distance between the input points. If a ≤ b keep both points, and if b ≤ a place both at the first input point. This does not assert a solution for larger n.
Source: https://mathoverflow.net/questions/248557
-/
namespace OMA.S_mo_248557

theorem main : ∀ {X : Type*} [MetricSpace X] (p q : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
    (∀ x y : X, min a b * dist p q ≤ a * dist x y + b * (dist x p + dist y q)) ∧
    (∃ x y : X, min a b * dist p q = a * dist x y + b * (dist x p + dist y q)) := by
  sorry
end OMA.S_mo_248557
