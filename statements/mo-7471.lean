import Mathlib

/-!
# Removing the quadratic term of a cubic

The question asks about Tschirnhaus transformations, substitutions that remove terms of a polynomial.
Formalized here: the first such step for a cubic: substituting `x = y - b/3` into `x³ + bx² + cx + d`
gives `y³ + (c - b²/3)y + (2b³/27 - bc/3 + d)`, with no `y²` term.

Source: https://mathoverflow.net/questions/7471
-/

namespace OMA.S_mo_7471

theorem main : ∀ b c d y : ℂ, (y - b / 3) ^ 3 + b * (y - b / 3) ^ 2 + c * (y - b / 3) + d =
      y ^ 3 + (c - b ^ 2 / 3) * y + (2 * b ^ 3 / 27 - b * c / 3 + d) := by
  sorry

end OMA.S_mo_7471
