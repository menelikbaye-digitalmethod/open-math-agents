import Mathlib

/-!
# A strict Lyapunov function for a nonlinear autonomous system

Source: https://math.stackexchange.com/questions/3707101
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Here is an example of the autonomous systems requested. For
x' = y - x³ and y' = -x - y³, the quadratic function x²+y² is
positive away from the equilibrium at the origin. Its derivative
along the system is -2(x⁴+y⁴), strictly negative away from zero.
-/

namespace OMA.S_mse_3707101

theorem main : ∀ (x y : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (y t-(x t)^3) t) (hy : HasDerivAt y (-x t-(y t)^3) t),
    HasDerivAt (fun s => (x s)^2+(y s)^2) (-2*((x t)^4+(y t)^4)) t ∧
    ((x t ≠ 0 ∨ y t ≠ 0) → 0 < (x t)^2+(y t)^2 ∧ -2*((x t)^4+(y t)^4) < 0) := by
  sorry

end OMA.S_mse_3707101
