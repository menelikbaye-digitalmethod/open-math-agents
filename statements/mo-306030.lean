import Mathlib

/-!
Source: https://mathoverflow.net/questions/306030
Credit: @joaonevess

The question asks whether the origin of the displayed two-dimensional system
is attractive: However, in case $\gamma\ne 1$ proving the attractiveness of
the origin is not obvious (and perhaps not even true!). It then reports
numerical evidence for failure of attraction at γ = 0.001 and ω = 10.

The variables x₁ and x₂ are real functions of time, and the displayed
differential equations are imposed at every nonnegative time. Attraction at
time zero means that from every initial point in some neighborhood of the
origin the solution tends to zero in both coordinates as time tends to
positive infinity. We express this by asking for a convergent solution from
each such point. The vector field is linear in the state with continuous
coefficients, so the ordinary initial value problem has a unique trajectory.
The neighborhood is expressed by strict coordinate bounds using one common
positive radius. The parameters range over the positive reals, including the
case γ = 1 whose attractiveness the question observes.

The sole answer attempts a stability proof using Floquet theory. The
disproof here instead confirms the numerical example in the question.
At γ = 0.001 and ω = 10 a time-dependent quadratic function increases
along the system and is positive on every nonzero initial point of the form
(r,r). This rules out convergence for initial points arbitrarily close to zero.
-/

namespace OMA.S_mo_306030

open Filter Topology

def solves (γ ω : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt x₁ (-x₁ t - Real.cos (ω * t) * x₁ t + Real.cos (ω * t) * x₂ t) t ∧
    HasDerivAt x₂ (-γ * x₂ t - Real.cos (ω * t) * x₂ t + Real.cos (ω * t) * x₁ t) t

theorem main : ∀ (γ ω : ℝ), 0 < γ → 0 < ω →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ℝ), |a| < δ → |b| < δ →
      ∃ x₁ x₂ : ℝ → ℝ, x₁ 0 = a ∧ x₂ 0 = b ∧ solves γ ω x₁ x₂ ∧
        Tendsto x₁ atTop (𝓝 0) ∧ Tendsto x₂ atTop (𝓝 0) := by
  sorry

end OMA.S_mo_306030
