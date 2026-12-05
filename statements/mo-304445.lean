import Mathlib

/-!
# The zeta-regularized determinant of the circle from `ζ_{S¹}(s) = 2ζ(2s)`

Source: https://mathoverflow.net/questions/304445, question body (the example after the
question proper): "if `M = S¹`, then `ζ_{S¹}(s) = 2ζ(2s)`, for the usual Riemann zeta function,
and `exp(-ζ_{S¹}'(0)) = 2π`".

Conventions: `ζ_{S¹}` is taken to be the function the question gives, `s ↦ 2 ζ(2s)` with
Mathlib's `riemannZeta` (its analytic continuation, so the derivative at `0` makes sense;
`riemannZeta` is differentiable away from `1`), and `ζ_{S¹}'(0)` is the complex derivative
`deriv` at `0`. The claim stated is that `exp(-ζ_{S¹}'(0)) = 2π`.

Not stated: the first half of the example (that the spectral zeta function of the Laplacian of
the circle is `2ζ(2s)`, which depends on the length of the circle), and the question proper
(whether `e^{-ζ'(0)} / Vol(M)` is the volume of a natural parameter space).

Credit: @yhay81
-/

namespace OMA.S_mo_304445

/-- With `ζ_{S¹}(s) = 2 ζ(2s)`, `exp(-ζ_{S¹}'(0)) = 2π`. -/
theorem main : Complex.exp (-(deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0)) = 2 * Real.pi := by
  sorry

end OMA.S_mo_304445
