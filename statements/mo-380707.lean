import Mathlib

/-!
# Irrationality of a quadratic-related real number

Under the hypotheses of the question, if α > 2 is irrational and
α + β + 1/β = 0, then β is negative and irrational. This supplies a
preliminary qualitative fact without asserting a bound on irrationality
measures or the Brjuno property.

Source: https://mathoverflow.net/questions/380707
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_380707

theorem main : ∀ α β : ℝ, 2 < α → Irrational α → α + β + 1 / β = 0 →
    β < 0 ∧ Irrational β := by sorry

end OMA.S_mo_380707