import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_153004

/-- Reflection formula for the upper half-plane Green function, evaluated at a
boundary-normal coordinate (t) varying inward from the origin. -/
noncomputable def green (x y t : ℝ) : ℝ :=
  (Real.log (x^2 + (y + t)^2) - Real.log (x^2 + (y - t)^2)) / (4 * Real.pi)

/-- The Poisson kernel at the origin of the smooth upper half-plane has
infinite area integral. The first coordinate of the product is height. -/
theorem main :
    (∀ x y : ℝ, 0 < y →
      HasDerivAt (green x y) (y / (Real.pi * (x^2 + y^2))) 0) ∧
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) = ∞ := by
  sorry

end OMA.S_mo_153004
