import Mathlib

/-!
# Sharp lower bound for Dedekind eta on horizontal lines

Source: https://mathoverflow.net/questions/509987

For every y > 0, the exact minimum over real x is
`‖η(i/y)‖ / √y`, attained at x = 0. For 0 < y ≤ 1 this implies
an explicit uniform lower bound with constant `‖η(i)‖ exp(π/12)`.
-/
namespace OMA.S_mo_509987

open Complex ModularForm

def atXY (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

noncomputable def lowerConstant : ℝ := ‖eta I‖ * Real.exp (Real.pi / 12)

theorem main :
    (∀ y : ℝ, 0 < y → IsLeast (Set.range (fun x : ℝ => ‖eta (atXY x y)‖))
      (‖eta (atXY 0 y⁻¹)‖ / Real.sqrt y)) ∧
    0 < lowerConstant ∧
    ∀ x y : ℝ, 0 < y → y ≤ 1 →
      lowerConstant * Real.exp (-(Real.pi / (12 * y))) / Real.sqrt y ≤ ‖eta (atXY x y)‖ := by
  sorry

end OMA.S_mo_509987
