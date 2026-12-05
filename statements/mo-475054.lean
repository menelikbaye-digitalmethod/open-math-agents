import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
Problem: mo-475054 — Bounded solutions of nonlinear third-order ODEs
Source: https://mathoverflow.net/questions/475054
LeftToSolve: https://lefttosolve.com/p/mo-475054

Does there exist a locally Lipschitz function `f : ℝ → ℝ` such that every initial value
problem for the nonlinear third-order ODE `x'''(t) = -f(x(t))` admits a global solution
on `[0, ∞)` and all solutions on `[0, ∞)` remain bounded for `t ∈ [0, ∞)`?
-/

namespace OMA.S_mo_475054

/-- `(x, v, a)` solves the third-order ODE `x'''(t) = -f(x(t))` on `[0, ∞)`, where
`v = x'` and `a = x''`. -/
def IsThirdOrderSol (f x v a : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, HasDerivAt x (v t) t) ∧
  (∀ t ≥ 0, HasDerivAt v (a t) t) ∧
  (∀ t ≥ 0, HasDerivAt a (-f (x t)) t)

/--
Does there exist a locally Lipschitz function `f : ℝ → ℝ` such that for every initial condition
`(x₀, v₀, a₀) ∈ ℝ³` there exists a solution `(x, v, a)` of `x'''(t) = -f(x(t))` on `[0, ∞)`
with `x(0) = x₀`, `x'(0) = v₀`, `x''(0) = a₀`, and every solution on `[0, ∞)` is bounded?
-/
theorem main :
    ∃ f : ℝ → ℝ,
      LocallyLipschitz f ∧
      (∀ x₀ v₀ a₀ : ℝ, ∃ x v a : ℝ → ℝ,
        x 0 = x₀ ∧ v 0 = v₀ ∧ a 0 = a₀ ∧ IsThirdOrderSol f x v a) ∧
      (∀ x v a : ℝ → ℝ, IsThirdOrderSol f x v a →
        ∃ M : ℝ, ∀ t ≥ 0, |x t| ≤ M) := by
  sorry

end OMA.S_mo_475054
