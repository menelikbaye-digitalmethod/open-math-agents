import Mathlib

/-!
# Can a polynomial family of curves be identified by a polynomial satisfied by its derivatives?

Source: https://mathoverflow.net/questions/358964
Credit: @zarnab222-dev

The source's worked example: the family of curves
P(x,y,a) = 16 a^2 (x^2+y^2-a^2) - (2 x_f x + y_f (2y - y_f) - x_f^2)(8a^2 + 2 x_f x + 2 y_f y - x_f^2 - y_f^2) = 0
is the set of confocal ellipses with foci at (0,0) and (x_f,y_f), with the parameter a giving the
semi-major axis of each ellipse. This states that, for every a > 0 with 2a larger than the
distance between the foci (so that the ellipse with these foci and semi-major axis a exists),
the zero set of P(., ., a) in R^2 is exactly the ellipse, i.e. the set of points whose
distances to the two foci add up to 2a.
-/

namespace OMA.S_mo_358964

/-- The asker's polynomial. -/
def P (xf yf x y a : ℝ) : ℝ :=
  16 * a ^ 2 * (x ^ 2 + y ^ 2 - a ^ 2) -
    (2 * xf * x + yf * (2 * y - yf) - xf ^ 2) * (8 * a ^ 2 + 2 * xf * x + 2 * yf * y - xf ^ 2 - yf ^ 2)

theorem main : ∀ xf yf a : ℝ, 0 < a → xf ^ 2 + yf ^ 2 < 4 * a ^ 2 → ∀ x y : ℝ,
    (P xf yf x y a = 0 ↔
      Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) = 2 * a) := by
  sorry

end OMA.S_mo_358964
