import Mathlib

/-!
# No terminal-time C1,2 classical solution to a logarithmic-curvature PDE

Source: https://mathoverflow.net/questions/395137
Credit: @jaredwilder

READING CHOICES:
- The PDE is 2 u_t = log(-u_xx) on (0,1) times (-1,1), retaining the sign and logarithm domain exactly.
- The terminal value u(1,x)=0 is imposed throughout the original spatial interior.
- The Dirichlet boundary conditions u(t,-1)=u(t,1)=0 are also retained for the source time interval [0,1).
- Classical regularity up to the terminal time is made explicit: the time derivative and spatial second derivative at the interior point x=0 are continuous in time, including at t=1.
- Strict concavity -u_xx>0 throughout the interior ensures the logarithm has the intended positive real argument.
- The conclusion is nonexistence in this terminal-regular classical solution class, not a claim that no singular or weak solution exists.
- The contradiction uses the terminal spatial second derivative being zero and the identity -u_xx = exp(2 u_t), which precludes its tending to zero with bounded continuous u_t.
-/

namespace OMA.S_mo_395137

/-- No twice-space-differentiable, once-time-differentiable classical solution
with terminal-regular derivatives can satisfy the source PDE and zero
terminal/boundary conditions. -/
theorem main : ∀ (u : ℝ → ℝ → ℝ),
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, u 1 x = 0) →
    (∀ t ∈ Set.Ico (0 : ℝ) 1, u t (-1) = 0 ∧ u t 1 = 0) →
    Continuous (fun t => deriv (fun s => u s 0) t) →
    Continuous (fun t => deriv (fun x => deriv (fun y => u t y) x) 0) →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      0 < -deriv (fun y => deriv (fun z => u t z) y) x) →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      2 * deriv (fun s => u s x) t =
        Real.log (-deriv (fun y => deriv (fun z => u t z) y) x)) → False := by
  sorry

end OMA.S_mo_395137
