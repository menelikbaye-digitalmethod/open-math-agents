import Mathlib

/-!
# Euclidean case of the induced metric

For L(x,y)=(x²+y²)/2, the coordinate derivatives are x and y, and their
second derivatives are 1. These are the diagonal Hessian entries underlying
the induced Euclidean metric on the unit circle. No claim about general
Banach norms or their geodesics is made.

Source: https://mathoverflow.net/questions/46692
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_46692

theorem main : ∀ x y : ℝ,
  deriv (fun t : ℝ => (t^2+y^2)/2) x = x ∧
  deriv (fun t : ℝ => (x^2+t^2)/2) y = y ∧
  deriv (fun z : ℝ => deriv (fun t : ℝ => (t^2+y^2)/2) z) x = 1 ∧
  deriv (fun z : ℝ => deriv (fun t : ℝ => (x^2+t^2)/2) z) y = 1 := by sorry

end OMA.S_mo_46692