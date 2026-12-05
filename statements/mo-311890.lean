import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Analytic continuation of an NLS soliton

Source: https://mathoverflow.net/questions/311890
Credit: @yhay81

The question considers the soliton `ψ(t, x) = e^{it/2} Q(|x|)` of the nonlinear Schrödinger
equation, where `Q` solves `(1) Q''(r) + ((d-1)/r) Q'(r) + 2 Q(r)^p - Q(r) = 0` with `Q'(0) = 0`,
`Q > 0` and `Q(x) → 0` as `x → ∞`, and asks about the analytic continuation of `Q`. A comment
(Terence Tao) says: "In the case `d = 1`, `p = 3`, `Q` is basically the hyperbolic secant
function (up to some normalising constants)."

Stated here: for `d = 1` and `p = 3` the hyperbolic secant `Q(x) = 1 / cosh x` itself (the
normalising constants turn out to be `1`) has all the properties required of `Q`: it is `C²`,
satisfies `Q'' + 2Q³ - Q = 0` (equation (1) with `d = 1`, `p = 3`) on all of `ℝ`, `Q'(0) = 0`,
`Q > 0`, and `Q(x) → 0` as `x → ∞`.

Not stated here: the uniqueness of `Q(0)`, the comment's remark on other `p` (fractional powers
of the hyperbolic secant), and the questions on analytic continuation and singularities.
-/

namespace OMA.S_mo_311890

open Filter Topology

/-- The hyperbolic secant. -/
noncomputable def Q (x : ℝ) : ℝ := (Real.cosh x)⁻¹

/-- `sech` is the ground state for `d = 1`, `p = 3`. -/
theorem main :
    ContDiff ℝ 2 Q ∧ (∀ x, deriv (deriv Q) x + 2 * Q x ^ 3 - Q x = 0) ∧ deriv Q 0 = 0 ∧
      (∀ x, 0 < Q x) ∧ Tendsto Q atTop (𝓝 0) := by
  sorry

end OMA.S_mo_311890
