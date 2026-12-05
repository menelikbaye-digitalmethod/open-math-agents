import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A non-linear PDE `v²v_t = v_{xx}v - v_x²`

Source: https://mathoverflow.net/questions/438415 (2023).
Credit: @yhay81

Trying separated solutions `v(t,x) = f(t) g(x)` of the question's PDE leads to the ODE
`(g'' g - g'²) / g³ = C`. A comment rewrites it as `C e^h = h''` with `h = log g`, and the asker
replies: "The solution is `h(x) = log(1 + tan²((a + x)/(2b))) - log(2 C b²)`."

Stated here: that this `h` solves `h'' = C e^h`: for real `a`, `b ≠ 0` and `C > 0`, at every
`x` with `cos((a + x)/(2b)) ≠ 0` one has `h''(x) = C e^{h(x)}`.

Not stated here: the remark that these separated solutions cannot meet the boundary conditions,
and the well-posedness question for the PDE.
-/

namespace OMA.S_mo_438415

/-- `h(x) = log(1 + tan²((a + x)/(2b))) - log(2 C b²)`. -/
noncomputable def h (a b C : ℝ) (x : ℝ) : ℝ :=
  Real.log (1 + Real.tan ((a + x) / (2 * b)) ^ 2) - Real.log (2 * C * b ^ 2)

/-- `h'' = C e^h` wherever `cos((a + x)/(2b)) ≠ 0`. -/
theorem main :
    ∀ a b C : ℝ, b ≠ 0 → 0 < C → ∀ x : ℝ, Real.cos ((a + x) / (2 * b)) ≠ 0 →
      deriv (deriv (h a b C)) x = C * Real.exp (h a b C x) := by
  sorry

end OMA.S_mo_438415
