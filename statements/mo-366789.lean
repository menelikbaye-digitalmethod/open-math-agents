import Mathlib

/-!
# MathOverflow 366789: local solvability and the Cauchy-Kovalevskaya theorem

Source: https://mathoverflow.net/questions/366789
-- Credit: @max-otc

Claim: the second-order system in independent variables `t, x` and dependent variables `u, v`

  `u_t = v`,  `v_tt = u_x`

is not locally solvable in the sense of Olver, *Applications of Lie Groups to Differential
Equations*, 2nd ed., Def. 2.70, as quoted in the question. That is, the variety `V(Δ)` cut out
by the two equations in second-order jet space does not coincide with the solution variety
`S(Δ)`. `S(Δ)` consists of the points of `V(Δ)` that are the 2-jet at `x₀` of an analytic
solution defined in a neighbourhood of `x₀`.

The asker contrasts this with Olver's statement that systems in general Kovalevskaya form are
locally solvable, and asks whether this system is in that form. Only the claim about this
system is stated here. The general statement and the definition of general Kovalevskaya form
are not formalized.

Conventions: a point of the base is `(t, x) : ℝ × ℝ`. A point of second-order jet space
consists of a base point and, for each of `u` and `v`, the value and the partial derivatives
`t, x, tt, tx, xx`. Mixed partials are a single coordinate. `V(Δ)` is cut out only by the
two equations, with none of their differential consequences. Since `S(Δ) ⊆ V(Δ)` by
definition, local solvability means that the two sets are equal.
-/

namespace OMA.S_mo_366789

open Topology Filter

/-- The second-order jet coordinates of one dependent variable. -/
structure Coords where
  val : ℝ
  t : ℝ
  x : ℝ
  tt : ℝ
  tx : ℝ
  xx : ℝ

/-- A point of second-order jet space. The base point is `(t, x)`. -/
structure Jet where
  base : ℝ × ℝ
  u : Coords
  v : Coords

/-- Partial derivative with respect to `t`, the first coordinate. -/
noncomputable def Dt (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (1, 0)

/-- Partial derivative with respect to `x`, the second coordinate. -/
noncomputable def Dx (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (0, 1)

/-- The second-order jet coordinates of the function `f` at `p`. -/
noncomputable def coordsAt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Coords :=
  ⟨f p, Dt f p, Dx f p, Dt (Dt f) p, Dt (Dx f) p, Dx (Dx f) p⟩

/-- Membership in the variety `V(Δ)`. -/
def InV (J : Jet) : Prop :=
  J.u.t = J.v.val ∧ J.v.tt = J.u.x

/-- Membership in the solution variety `S(Δ)`. -/
def InS (J : Jet) : Prop :=
  InV J ∧ ∃ U W : ℝ × ℝ → ℝ,
    AnalyticAt ℝ U J.base ∧ AnalyticAt ℝ W J.base ∧
    (∀ᶠ p in 𝓝 J.base, Dt U p = W p ∧ Dt (Dt W) p = Dx U p) ∧
    coordsAt U J.base = J.u ∧ coordsAt W J.base = J.v

/-- Olver's local solvability for this system: `V(Δ) = S(Δ)`. -/
def LocallySolvable : Prop :=
  {J | InV J} = {J | InS J}

theorem main : ¬ LocallySolvable := by
  sorry

end OMA.S_mo_366789
