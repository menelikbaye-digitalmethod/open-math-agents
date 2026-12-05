import Mathlib

/-! # Gauss Bonnet theorem calculation for pseudosphere
https://mathoverflow.net/questions/312885 -/

namespace OMA.S_mo_312885

/-- In geodesic polar coordinates on a regular disk of curvature `-1 / R^2`,
`f` is the angular scale in the metric `dr² + f(r)² dθ²`. Thus `2π f(r)`
is the circumference, `2π ∫ f` is the area, and `f'(a)/f(a)` is the
signed geodesic curvature for the positively oriented rim. These formulas
apply to a pseudosphere wherever the full geodesic disk is defined. -/
theorem main :
    (∀ R a : ℝ, 0 < R → 0 < a →
      let f : ℝ → ℝ := fun r => R * Real.sinh (r / R)
      let area : ℝ := 2 * Real.pi * (∫ r in (0 : ℝ)..a, f r)
      let rim : ℝ := 2 * Real.pi * f a
      (-1 / R^2) * area = 2 * Real.pi * (1 - Real.cosh (a / R)) ∧
      (deriv f a / f a) * rim = 2 * Real.pi * Real.cosh (a / R) ∧
      (-1 / R^2) * area + (deriv f a / f a) * rim = 2 * Real.pi) ∧
    (∀ R : ℝ, 0 < R → ∃ a : ℝ, 0 < a ∧
      2 * Real.pi * (1 - Real.cosh (a / R)) = -Real.pi / 2 ∧
      2 * Real.pi * Real.cosh (a / R) = 5 * Real.pi / 2) := by
  sorry

end OMA.S_mo_312885
