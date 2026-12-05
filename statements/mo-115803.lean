import Mathlib

/-!
# The PDE $u_t=u_{xx}-u_{yy}$ (Smoothness question)

Source: https://mathoverflow.net/questions/115803
Credit: @isaiahadams7

The post asks:
'How does this PDE compare to the standard parabolic and hyperbolic PDE's in the following categories:
[...]
Smoothness: are solutions infinitely smooth or does the smoothness depend on boundary conditions?'

`main` answers the smoothness question negatively: there is a classical (twice continuously
differentiable) solution `u(t,x,y)` of $u_t=u_{xx}-u_{yy}$ on all of $\mathbb{R}^3$ that is not
infinitely differentiable. The fundamental solution and propagation speed questions are NOT covered.

Reading choices:
* A solution is a function `u : ℝ → ℝ → ℝ → ℝ`, with arguments in the order `t x y`, defined on
  all of $\mathbb{R}^3$, whose uncurried form on `ℝ × ℝ × ℝ` is `ContDiff ℝ 2` (a classical
  solution, so all derivatives in the equation exist and are continuous).
* The equation is required pointwise everywhere, with $u_t$, $u_{xx}$, $u_{yy}$ written as iterated
  one-variable `deriv`s in the respective variable.
* Infinitely smooth means `ContDiff ℝ ∞` of the uncurried function (C^∞ in Mathlib).
* The answer is read as no: `main` is the existence of a C^2 solution that is not C^∞.

Disclosure: the comment by Robert Bryant already answers this: a nonsmooth solution $u(x,y)$ of
$u_{xx}-u_{yy}=0$ is a solution, so solutions need not be infinitely smooth; the asker's edit
records this. The answer by Alexandre Eremenko discusses only exponential solutions.
-/

open scoped ContDiff

namespace OMA.S_mo_115803

/-- There is a twice continuously differentiable solution `u(t,x,y)` on all of ℝ^3 of
`u_t = u_xx - u_yy` that is not infinitely differentiable. -/
theorem main : ∃ u : ℝ → ℝ → ℝ → ℝ,
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) ∧
    (∀ t x y : ℝ, deriv (fun s => u s x y) t =
      deriv (fun s => deriv (fun r => u t r y) s) x -
      deriv (fun s => deriv (fun r => u t x r) s) y) ∧
    ¬ ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2) := by
  sorry

end OMA.S_mo_115803
