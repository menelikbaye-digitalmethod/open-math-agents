import OMAStatements.S_mo_184928
import Mathlib
-- Problem mo-184928: it is not true that every nonzero polynomial invariant under the rotation
-- by 2π/n and odd in y forces n to be odd (and the polynomial to be a multiple of Im[(x+iy)^n]).
-- Upstream: statements/mo-184928.lean (declaration OMA.S_mo_184928.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Counterexample: n = 4 and p = x^3 y - x y^3 = Im[(x+iy)^4] / 4. The rotation by 2π/4 = π/2 sends
-- (x, y) to (-y, x), and p(-y, x) = -y^3 x + y x^3 = p(x, y); clearly p(x, -y) = -p(x, y); p ≠ 0
-- since p(1, 2) = -6; but 4 is not odd.

namespace OMA.P_mo_184928

open MvPolynomial OMA.S_mo_184928

private noncomputable def p : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 * X 1 - X 0 * X 1 ^ 3

private theorem p_eval (a b : ℝ) : eval ![a, b] p = a ^ 3 * b - a * b ^ 3 := by
  simp [p]

private theorem sol : type_of% @OMA.S_mo_184928.main := by
  intro h
  have hne : p ≠ 0 := by
    intro h0
    have := p_eval 1 2
    rw [h0, map_zero] at this
    norm_num at this
  have hrot : RotInvariant 4 p := by
    intro x y
    have hθ : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [hθ, Real.cos_pi_div_two, Real.sin_pi_div_two, p_eval, p_eval]
    ring
  have hodd : OddInY p := by
    intro x y
    rw [p_eval, p_eval]
    ring
  grind
end OMA.P_mo_184928

theorem OMA.solution : type_of% @OMA.S_mo_184928.main := OMA.P_mo_184928.sol
