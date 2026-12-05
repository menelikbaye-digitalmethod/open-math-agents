import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Analyticity of one-dimensional PDE solutions with respect to the space variable

Source: https://mathoverflow.net/questions/146998/analyticity-of-one-dimensional-pde-solutions-with-respect-to-the-space-variable (Andrew, 6 November 2013; CC BY-SA 3.0).
Credit: @dzako

Question: Let `n > 1` and let `u` be a solution of a linear constant-coefficient PDE
  `u_t - ∑_{k=0}^n a_k ∂_x^k u = 0`, `a_k ∈ ℂ`, `a_n ≠ 0`,
in some neighborhood of a point `(x₀, t₀)` in the plane. Is it true that `x ↦ u(x, t₀)` is
real-analytic in some neighborhood of `x₀`?

Conventions:
* The plane is `ℝ × ℝ` with coordinates `(x, t)`.
* Smooth (`C^∞`) solutions on an open neighborhood `U` of `(x₀, t₀)` are quantified over
  (`ContDiffOn ℝ ∞ u U`); a counterexample in `C^∞` refutes the claim for classical solutions of
  every regularity class `C^k` (`k ≥ n`) as well.
* `AnalyticAt ℝ (fun x => u (x, t₀)) x₀` is Mathlib's condition that `x ↦ u(x, t₀)` is
  real-analytic in a neighborhood of `x₀`.
* `main` states the affirmative answer ("yes, `u(·, t₀)` is analytic near `x₀`"); a disproof
  gives a counterexample.
-/

open scoped ContDiff

namespace OMA.S_mo_146998

/-- Does every smooth solution `u` of a constant-coefficient evolution PDE
`u_t - ∑_{k=0}^n a_k ∂_x^k u = 0` (`n > 1`, `a_n ≠ 0`) near `(x₀, t₀)` have `x ↦ u(x, t₀)`
real-analytic near `x₀`? -/
theorem main :
    ∀ (n : ℕ), 1 < n →
      ∀ (a : Fin (n + 1) → ℂ), a ⟨n, Nat.lt_succ_self n⟩ ≠ 0 →
        ∀ (x₀ t₀ : ℝ) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℂ),
          IsOpen U → (x₀, t₀) ∈ U →
          ContDiffOn ℝ ∞ u U →
          (∀ p ∈ U,
            deriv (fun t => u (p.1, t)) p.2 -
              ∑ k : Fin (n + 1), a k * iteratedDeriv k.val (fun x => u (x, p.2)) p.1 = 0) →
          AnalyticAt ℝ (fun x => u (x, t₀)) x₀ := by
  sorry

end OMA.S_mo_146998
