import Mathlib
/-!
# Moser's iteration for non homogeneous quasilinear elliptic PDE
https://mathoverflow.net/questions/190854

The displayed equation is homogeneous in the Hessian. After fixing the solution,
its linear coefficient field has quadratic form `Q`. A local gradient bound
supplies the two-sided bounds for uniformly elliptic theory; a lower bound alone
does not give a uniform interior Harnack inequality. The counterexample uses
positive smooth solutions on the square (-1,1)² and two fixed interior points.
-/
namespace OMA.S_mo_190854
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Q {n : ℕ} (p v : E n) := ‖v‖ ^ 2 + ‖p‖ ^ 2 * (inner ℝ p v) ^ 2
def xx (u : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun z => deriv (fun w => u w y) z) x
def yy (u : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (deriv (u x)) y

theorem main : (∀ (n : ℕ) (M : ℝ) (p v : E n), ‖p‖ ≤ M → ‖v‖ ^ 2 ≤ Q p v ∧ Q p v ≤ (1+M^4)*‖v‖^2) ∧
 (∀ L : ℝ, ∃ p v : E 1, L*‖v‖^2 < Q p v) ∧
 (∀ C : ℝ, ∃ (a : ℝ) (u : ℝ → ℝ → ℝ), 1 ≤ a ∧ ContDiff ℝ ⊤ (fun z : ℝ × ℝ => u z.1 z.2) ∧ (∀ x y : ℝ, |x| < 1 → |y| < 1 → 0 < u x y ∧ xx u x y + a * yy u x y = 0) ∧ C * u 0 0 < u (1/4) 0) := by sorry
end
end OMA.S_mo_190854
