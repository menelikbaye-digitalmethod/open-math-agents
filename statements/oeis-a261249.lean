import Mathlib

/-!
# OEIS A261249: classes of proper solutions of the Pell equation x^2 - D y^2 = +4

Source: https://oeis.org/A261249
Credit: Sudharsan Rajendiran

A261249(n) is the number of classes of proper solutions of `x^2 - D(n) y^2 = +4` for the
discriminants `D(n) = A079896(n)`. Wolfdieter Lang conjectures (in the comments) that for even
`D = 4r` (`r` not a square) with `a(n) = 0`, the numbers `r = D/4` coincide with Conway's
rectangular numbers A007969, and states that this is equivalent to the conjecture that
`X^2 - r Y^2 = +1` has an even fundamental positive solution `Y = y0` precisely for the numbers
`r` of A007969. We state this equivalent form: for every non-square `r ≥ 2`, the fundamental
(least positive) `y` of `X^2 - r Y^2 = 1` is even if and only if `r` is in A007969.

Conventions: membership in A007969 (rectangular numbers) is expressed by the characterization in
the A007969 entry (W. Lang): `r = C * B` with integers `B ≥ 1`, `C ≥ 2` such that
`C S^2 - B R^2 = 1` has an integer solution `(S, R)`. The fundamental `y0` is the least `y > 0`
for which some natural `x` satisfies `x^2 = r y^2 + 1`.
-/

namespace OMA.S_oeis_a261249

/-- The `y`-component of the fundamental positive solution of `X^2 - r Y^2 = 1`: the least
`y > 0` such that `x^2 = r y^2 + 1` for some natural number `x`. -/
noncomputable def y0 (r : ℕ) : ℕ :=
  sInf {y : ℕ | 0 < y ∧ ∃ x : ℕ, x ^ 2 = r * y ^ 2 + 1}

/-- Membership in A007969 (Conway's rectangular numbers), via the characterization in that entry:
`r = C * B` with `B ≥ 1`, `C ≥ 2`, and `C S^2 - B R^2 = 1` solvable in integers. -/
def IsRectangular (r : ℕ) : Prop :=
  ∃ B C : ℕ, 1 ≤ B ∧ 2 ≤ C ∧ C * B = r ∧ ∃ S R : ℤ, (C : ℤ) * S ^ 2 - (B : ℤ) * R ^ 2 = 1

theorem main :
    ∀ r : ℕ, 2 ≤ r → ¬ IsSquare r → (Even (y0 r) ↔ IsRectangular r) := by
  sorry

end OMA.S_oeis_a261249
