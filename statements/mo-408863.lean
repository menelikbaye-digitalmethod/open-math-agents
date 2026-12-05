import Mathlib

/-!
# Discriminant of an integral binary cubic form with `u = v`: congruences mod 4 and mod 16

For `g(x,y) = t x^3 + 3u x^2 y + 3v x y^2 + w y^3` with `u = v` the question gives the
discriminant `D(g) = (u^2 - t w)^2 - 4 u^2 (u - t)(u - w)` and states that, depending on whether
`u^2 - t w` is odd or even, one has `D(g) = 1 mod 4` or `D(g) = 0, 4 mod 16`. In particular
`D(g)` is never `8` or `12` mod 16, so forms with such discriminant cannot be brought to this shape.

This file formalizes exactly that stated congruence claim (for all integers `t, u, w`, with the
displayed formula for `D(g)`), together with its consequence. It does not address the open part of
the question (the converse when `D(f) = 1 mod 4` or `0, 4 mod 16`).

Source: https://mathoverflow.net/questions/408863
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* Integer `%` is the nonnegative remainder (`Int.emod`) for a positive modulus.
* Control: `t = 2, u = 0, w = 0` has `u^2 - t w` even and `D = 0`.
-/

namespace OMA.S_mo_408863

/-- The discriminant formula displayed in the question for `u = v`. -/
def D (t u w : ℤ) : ℤ := (u ^ 2 - t * w) ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)

theorem main : ∀ t u w : ℤ,
    ((u ^ 2 - t * w) % 2 = 1 → D t u w % 4 = 1) ∧
    ((u ^ 2 - t * w) % 2 = 0 → D t u w % 16 = 0 ∨ D t u w % 16 = 4) ∧
    D t u w % 16 ≠ 8 ∧ D t u w % 16 ≠ 12 := by
  sorry

end OMA.S_mo_408863
