import Mathlib

/-!
# A159671: the conjectured value of Landau's constant

Source: https://oeis.org/A159671
Credit: @faddat

OEIS: Continued fraction expansion of Landau's constant L. It is conjectured that
L = 0.5432589653429767... = Gamma(1/3) * Gamma(5/6) / Gamma(1/6).

Landau's constant L is defined as follows. Let F be the set of functions f holomorphic
on the open unit disc D with f'(0) = 1. For f in F let l(f) be the supremum of the radii
of the open discs contained in the image f(D). Then L is the infimum of l(f) over f in F.

Equivalently, L is the least upper bound of the set of real numbers r such that for
every f in F the image f(D) contains an open disc of radius r, and this is the form
stated below. (If r < L then every l(f) exceeds r, so every f(D) contains a disc of
radius r; and if every f(D) contains a disc of radius r then r <= l(f) for all f, so
r <= L.) The identity function shows that this set is bounded above by 1.
-/

namespace OMA.S_oeis_a159671

/-- The radii `r` such that every holomorphic `f` on the open unit disc with
`f'(0) = 1` has an image containing an open disc of radius `r`. -/
def landauRadii : Set ℝ :=
  {r : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → deriv f 0 = 1 →
    ∃ c : ℂ, Metric.ball c r ⊆ f '' Metric.ball 0 1}

/-- Conjecture: Landau's constant equals `Γ(1/3) Γ(5/6) / Γ(1/6)`. -/
theorem main :
    IsLUB landauRadii (Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)) := by
  sorry

end OMA.S_oeis_a159671
