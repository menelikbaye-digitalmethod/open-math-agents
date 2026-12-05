import Mathlib

/-!
# Nonuniqueness without a growth condition

The function u(x,y)=y is harmonic, has zero boundary values at y=0, and is
nonzero at y=1. It shows that the boundary equation alone does not specify a
unique solution without a growth or function-space condition. Its Sobolev
membership and the general boundary-value problem are not addressed.

Source: https://mathoverflow.net/questions/378439
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_378439

def u (_x y : ℝ) : ℝ := y

theorem main : ∀ x y : ℝ,
  deriv (fun s => deriv (fun t => u t y) s) x +
  deriv (fun s => deriv (fun t => u x t) s) y = 0 ∧
  u x 0 = 0 ∧ u x 1 = 1 := by sorry

end OMA.S_mo_378439