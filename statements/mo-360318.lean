import Mathlib
/-!
# Convergence of a nonlinear iterative sequence
Source: https://mathoverflow.net/questions/360318
Credit: @Aryan-Poonacha

The question is if the sequence of pairs will converge to the fixed point.
The final conjecture about unequal or nonpositive initial values is left out.
The question had no accepted answer on 2026-11-29. The answer and proof here
are this submission's own.
The update for a starts at t = 1 and the update for b starts at t = 0.
The displayed limit is the positive fixed point.
-/
namespace OMA.S_mo_360318

theorem main :
    ∀ (α β L : ℝ) (a b : ℕ → ℝ),
      0 < α → α < 1 → 0 < β → β < 1 → 0 < L →
      0 < a 0 → a 0 = b 0 → a 0 = a 1 →
      (∀ n : ℕ, a (n + 2) = (1 + α - β)^2 * a (n + 1)
        - 2 * α * (1 + α - β) * b (n + 1)
        + α^2 * a n + L / a (n + 1)) →
      (∀ n : ℕ, b (n + 1) = (1 + α - β) * a n - α * b n) →
      let r := (1 + α - β) / (1 + α)
      let s := Real.sqrt (L / ((1 - α^2) * (1 - r^2)))
      Filter.Tendsto (fun n : ℕ => (a (n + 1), b (n + 1)))
        Filter.atTop (nhds (s, r * s)) := by
  sorry

end OMA.S_mo_360318
