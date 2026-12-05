import Mathlib

/-!
# Solutions of a partial differential equations

Source: https://mathoverflow.net/questions/323422
Credit: @pankajarm

What is stated: the question asks how to solve the transport equation
`∂_t P(t,x) = ∂_x [(1+2x) P(t,x)]` on `[0,∞) × [0,b]` with boundary data `P(t,b) = g(t)` and
initial datum a point mass at `x = 0`. The explicit solution by characteristics is recorded as
`sol g b`: `P(t,x) = (1+2b)/(1+2x) * g(t + log((1+2x)/(1+2b))/2)` where
`(1+2x) e^{2t} ≥ 1+2b` (the region reached by the characteristics entering through `x = b`) and
`P(t,x) = 0` elsewhere. `main` says, for every `b > 0` and every differentiable `g`:
(1) `P(t,b) = g(t)` for all `t ≥ 0`;
(2) `P(0,x) = 0` for `0 < x < b` (the initial density vanishes away from the point mass at `0`);
(3) at every `(t,x)` with `t > 0`, `0 < x < b` off the separating characteristic
`(1+2x) e^{2t} = 1+2b`, both partial derivatives exist and
`∂_t P(t,x) = ∂_x [(1+2x) P(t,x)]`.
Reading choices: `g` is taken as a differentiable function on all of `ℝ` (only its values at
arguments `≥ 0` enter the formula). The partial derivatives are `deriv` of the one-variable
sections, and differentiability of both sections is asserted alongside the equation, so the
equation is not an artefact of the junk value of `deriv`. The characteristics satisfy
`dx/dt = -(1+2x)`, so they move to the left: the point mass placed at `x = 0` leaves `[0,b]` at
once and does not influence the solution for `x > 0`; this is why the initial condition appears
only as (2). Across the separating characteristic the solution may jump (when `g(0) ≠ 0`), so
the equation is asserted off that curve only.
Asks left out: the point mass itself at `x = 0` (not a function value), the range constraint
`P ∈ [0,1]` (it depends on `g`), and uniqueness.
How it is settled: proved; the three properties are checked directly from the formula in the
proof file.
-/

namespace OMA.S_mo_323422

/-- The solution by characteristics of `∂_t P = ∂_x [(1+2x) P]` with `P(t,b) = g(t)`. -/
noncomputable def sol (g : ℝ → ℝ) (b : ℝ) (t x : ℝ) : ℝ :=
  if 1 + 2 * b ≤ (1 + 2 * x) * Real.exp (2 * t) then
    (1 + 2 * b) / (1 + 2 * x) * g (t + Real.log ((1 + 2 * x) / (1 + 2 * b)) / 2)
  else 0

theorem main : ∀ (g : ℝ → ℝ) (b : ℝ), 0 < b → Differentiable ℝ g →
    (∀ t : ℝ, 0 ≤ t → sol g b t b = g t) ∧
    (∀ x : ℝ, 0 < x → x < b → sol g b 0 x = 0) ∧
    (∀ t x : ℝ, 0 < t → 0 < x → x < b → (1 + 2 * x) * Real.exp (2 * t) ≠ 1 + 2 * b →
      DifferentiableAt ℝ (fun s => sol g b s x) t ∧
      DifferentiableAt ℝ (fun y => (1 + 2 * y) * sol g b t y) x ∧
      deriv (fun s => sol g b s x) t = deriv (fun y => (1 + 2 * y) * sol g b t y) x) := by sorry

end OMA.S_mo_323422
