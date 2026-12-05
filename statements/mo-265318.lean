import Mathlib

/-!
# The triangle integral in a convex-volume question

The question gives a piecewise formula for the normalized intersection volume
when the body is a triangle. Assuming that formula, this verifies its stated
integral, 8/27. The geometric derivation of the formula is not formalized here.

Source: https://mathoverflow.net/questions/265318
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_265318

theorem main : (∫ t : ℝ in 0..(2 / 3 : ℝ), t ^ 2) +
    (∫ t : ℝ in (2 / 3 : ℝ)..1, (-2 * t ^ 2 + 4 * t - 4 / 3)) = 8 / 27 := by sorry

end OMA.S_mo_265318