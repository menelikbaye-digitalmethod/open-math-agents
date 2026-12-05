import Mathlib

/-!
# A polynomial identity behind a(5)+b(5)=c(5)+d(5)

Source: https://mathoverflow.net/questions/126852
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question states the identity, for the four linear forms
`-2y-1`, `x + y/3 - 1`, `y/3 - 1`, `x - 2y - 1`:

  (-2y-1)^5 + (x + y/3 - 1)^5 - (y/3 - 1)^5 - (x - 2y - 1)^5
    = (-35/81) * y * (-3x + 5y + 6) * x * (9x^2 - 15xy + 37y^2 - 18x + 30y + 18).

Formalization notes:
* Only this explicit identity is formalized, as an equality of values for all rationals `x, y`
  (equivalently an identity in `ℚ[x,y]`); I checked it symbolically. The questions Q1 and Q2 about
  irreducible factors of such polynomials are NOT formalized.
-/

namespace OMA.S_mo_126852

theorem main : ∀ x y : ℚ,
    (-2 * y - 1) ^ 5 + (x + y / 3 - 1) ^ 5 - (y / 3 - 1) ^ 5 - (x - 2 * y - 1) ^ 5 =
      (-35 / 81) * y * (-3 * x + 5 * y + 6) * x *
        (9 * x ^ 2 - 15 * x * y + 37 * y ^ 2 - 18 * x + 30 * y + 18) := by sorry

end OMA.S_mo_126852
