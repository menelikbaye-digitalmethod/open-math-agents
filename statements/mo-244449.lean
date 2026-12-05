import Mathlib

/-!
# Conditions for convergence to non-isolated fixed points

Source: https://mathoverflow.net/questions/244449
Credit: @jaredwilder

READING CHOICES:
- The source explicitly asserts the existence of counterexamples in which an
  autonomous dynamical system approaches a moving orbit in the LaSalle
  invariant set rather than any single fixed point. This is the definite
  mathematical assertion formalized here; the author's open-ended request
  for further sufficient conditions has no unique theorem to assert.
- The state space is taken to be real four-dimensional Euclidean space,
  with its standard product topology, as a concrete witness of existence.
- A non-isolated line of equilibria is certified by a parameterized map
  with arbitrarily close distinct equilibrium points.
- The vector field and trajectories are C1 through HasDerivAt and satisfy
  x'(t) = F(x(t)) at every real time.
- A nonnegative Lyapunov function has an infinitesimal decay condition
  expressed as V(p + h F(p)) ≤ V(p) for every p and 0 ≤ h ≤ 1.
- The moving orbit lies in the zero set of V and is nonconstant.
- Approaching a moving orbit means dist(x(t), y(t)) tends to zero as t→+∞.
  Not approaching a point means x(t) has no limit in the state space.
- The damped trajectory remains outside the zero set at every finite time,
  so it genuinely approaches the invariant orbit from outside.
- This is an explicit existence counterexample, not a universal claim that
  every system with non-isolated fixed points behaves this way.
-/

namespace OMA.S_mo_244449

abbrev Space := ℝ × ℝ × ℝ × ℝ

/-- Explicit failure of point convergence even with a nonisolated family
of fixed points, a Lyapunov decrease condition, and convergence to a
moving invariant trajectory. -/
theorem main :
    ∃ (F : Space → Space) (V : Space → ℝ)
      (x y : ℝ → Space) (fixed : ℝ → Space),
      (∀ a : ℝ, F (fixed a) = 0) ∧
      (∀ a ε : ℝ, 0 < ε →
        ∃ b : ℝ, b ≠ a ∧ dist (fixed b) (fixed a) < ε) ∧
      (∀ p : Space, 0 ≤ V p) ∧
      (∀ (p : Space) (h : ℝ), 0 ≤ h → h ≤ 1 →
        V (p + h • F p) ≤ V p) ∧
      (∀ t : ℝ, HasDerivAt x (F (x t)) t) ∧
      (∀ t : ℝ, HasDerivAt y (F (y t)) t) ∧
      (∀ t : ℝ, V (y t) = 0) ∧
      (∀ t : ℝ, 0 < V (x t)) ∧
      Filter.Tendsto (fun t : ℝ => dist (x t) (y t))
        Filter.atTop (nhds 0) ∧
      ¬ (∃ p : Space, Filter.Tendsto x Filter.atTop (nhds p)) ∧
      (∃ s t : ℝ, y s ≠ y t) := by
  sorry

end OMA.S_mo_244449
