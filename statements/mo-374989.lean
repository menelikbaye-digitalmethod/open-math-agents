import Mathlib

/-!
Title: Nonconvex optimization with linear constraints
Source: https://mathoverflow.net/questions/374989

Counterexample to a guaranteed global-minimizer algorithm: even with a
Lipschitz derivative and a nonempty feasible half-line (`-x ≤ 0`), the
objective need not have a minimizer. The strict midpoint inequality witnesses
nonconvexity on the feasible set itself.
-/
namespace OMA.S_mo_374989

theorem main :
    let f : ℝ → ℝ := fun x => -x + 2 * Real.sin x
    (∀ x : ℝ, HasDerivAt f (-1 + 2 * Real.cos x) x) ∧
    (∀ x y : ℝ, |(-1 + 2 * Real.cos x) - (-1 + 2 * Real.cos y)| ≤ 2 * |x - y|) ∧
    (f 0 + f Real.pi) / 2 < f (Real.pi / 2) ∧
    ¬ ∃ x : ℝ, 0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → f x ≤ f y := by
  sorry

end OMA.S_mo_374989
