import Mathlib
/-!
# Bounded solution of a non-autonomous ODE
Source: https://mathoverflow.net/questions/382305
Credit: @Aryan-Poonacha
I would like to prove, for $\alpha$ small enough, the existence of a bounded function $y$ such that the unique solution of this Cauchy problem writes:
$$
\frac{\alpha}{g(t)}=1+\alpha t-\alpha\log(1+\alpha t)-\alpha y(t),\quad y(0)=0.
$$

The later request for a proof directly from the differential equation for y,
including its special case h = 0, is left out. There was no accepted answer on
2026-11-29. The answer and proof for the edited small-data question are this
submission’s own. The source comments explain the revision.
The time domain is the closed nonnegative half-line, with a right derivative at zero.
Solutions represented by real functions are compared only on this time domain.
-/
namespace OMA.S_mo_382305

theorem main : ∀ (h : ℝ → ℝ), AnalyticAt ℝ h 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 0 < α → α < ε →
      let sol := fun g : ℝ → ℝ =>
        g 0 = α ∧ ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt g
            (-((g t) ^ 2) + (g t) ^ 3 + (g t) ^ 4 * h (g t))
            (Set.Ici 0) t
      ∃ g y : ℝ → ℝ, sol g ∧
        (∀ u : ℝ → ℝ, sol u → Set.EqOn u g (Set.Ici 0)) ∧
        y 0 = 0 ∧
        (∃ C : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), |y t| ≤ C) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), g t ≠ 0 ∧
          α / g t = 1 + α * t - α * Real.log (1 + α * t) - α * y t := by
  sorry

end OMA.S_mo_382305
