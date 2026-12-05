import Mathlib

/-!
# Entire solutions of the Ginzburg-Landau equation in the plane

Source: https://mathoverflow.net/questions/435908
Credit: @pankajarm

What is stated: the first question of the post, `Are all solutions u : R^2 -> C of the
Ginzburg-Landau equation -Δu = u (1 - |u|^2) radially symmetric?`, answered in the negative:
there is a classical solution `u` on the whole plane (`IsGLSolution u`) which is not radially
symmetric (`¬ IsRadial u`).
Reading choices: a function on the plane is `u : ℝ × ℝ → ℂ`. A solution is a twice continuously
differentiable `u` (as a function of two real variables) with `-(u_xx + u_yy) = u (1 - |u|^2)` at
every point, the Laplacian being written out as the sum of the second derivatives in x and in y.
Radially symmetric is read in the generous sense used for Ginzburg-Landau vortices (the sense of
the Mironescu theorem quoted in the post, where the radial solutions are `f(r) e^{i d θ}` up to
the symmetries of the equation): for SOME centre `c` in the plane, SOME integer degree `d` and
SOME complex-valued profile `f`, `u (c + r (cos θ, sin θ)) = f r * e^{i d θ}` for all `r ≥ 0` and
all `θ`. The case `d = 0`, `c = 0` is the plain notion `u` depends only on `|x|`; a complex `f`
absorbs constant phase factors, negative `d` absorbs complex conjugation, `c` absorbs
translations. So the solution exhibited is not radial in any of these senses.
Asks left out: the second question (what if in addition the integral of `(1 - |u|^2)^2` over the
plane is finite) is not addressed; the example below has constant modulus `4/5`, so that integral
is infinite for it.
How it is settled: refuted by the plane wave `u(x, y) = (4/5) e^{i (3/5) x}`, for which
`-Δu = (9/25) u = u (1 - 16/25)`; it is checked in the proof file that it has no centre of
radial symmetry.
-/

namespace OMA.S_mo_435908

/-- `u` is a classical (twice continuously differentiable) solution on the whole plane of the
Ginzburg-Landau equation `-Δu = u (1 - |u|^2)`. -/
def IsGLSolution (u : ℝ × ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ x y : ℝ,
    -(deriv (deriv (fun t : ℝ => u (t, y))) x + deriv (deriv (fun t : ℝ => u (x, t))) y)
      = u (x, y) * (1 - ((‖u (x, y)‖ : ℝ) : ℂ) ^ 2)

/-- `u` is radially symmetric: about some centre `c` it has the form `f(r) e^{i d θ}` in polar
coordinates, for some integer `d` and some profile `f`. -/
def IsRadial (u : ℝ × ℝ → ℂ) : Prop :=
  ∃ (c : ℝ × ℝ) (d : ℤ) (f : ℝ → ℂ), ∀ r θ : ℝ, 0 ≤ r →
    u (c.1 + r * Real.cos θ, c.2 + r * Real.sin θ)
      = f r * Complex.exp ((d : ℂ) * (θ : ℂ) * Complex.I)

theorem main : ∃ u : ℝ × ℝ → ℂ, IsGLSolution u ∧ ¬ IsRadial u := by sorry

end OMA.S_mo_435908
