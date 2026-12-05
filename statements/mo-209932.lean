import Mathlib

/-! # Bounding distance between geodesics in manifolds with nonpositive curvature
https://mathoverflow.net/questions/209932 -/

namespace OMA.S_mo_209932

/-- Metric form on a geodesic CAT(0) space, expressed by the squared-distance
comparison inequality. For (b) we use the proposed unit-time observation
of the geodesic flow, represented by translation of the complete geodesics. -/
theorem main :
    ∀ {X : Type*} [MetricSpace X],
    (∀ x y : X, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ m : X,
      dist x m = s * dist x y ∧ dist m y = (1-s) * dist x y) →
    (∀ (x y m z : X) (s : ℝ), s ∈ Set.Icc 0 1 →
      dist x m = s * dist x y → dist m y = (1-s) * dist x y →
      dist z m ^ 2 ≤ (1-s) * dist z x ^ 2 + s * dist z y ^ 2 -
        s * (1-s) * dist x y ^ 2) →
    ∀ (σ τ : ℝ → X),
      (∀ u v, dist (σ u) (σ v) = |u-v|) →
      (∀ u v, dist (τ u) (τ v) = |u-v|) →
      ∀ (T t : ℝ), t ∈ Set.Icc 0 T →
        let D := fun a : ℝ => sSup ((fun r : ℝ => dist (σ (a+r)) (τ (a+r))) '' Set.Icc 0 1)
        (dist (σ t) (τ t) ≤ dist (σ 0) (τ 0) + dist (σ T) (τ T)) ∧
        (D t ≤ D 0 + D T) := by sorry

end OMA.S_mo_209932
