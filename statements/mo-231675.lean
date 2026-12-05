import Mathlib

/-!
# The one-dimensional Ehrhart polynomial

For n = 1 in the question, the dilated simplex consists of nonnegative
integers x satisfying x/d ≤ t, with d positive. These are exactly
0,...,dt, so the Ehrhart polynomial is dt+1 and both coefficients are positive.

Source: https://mathoverflow.net/questions/231675
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_231675

theorem main : ∀ d t : ℕ, 0 < d →
    (∀ x : ℕ, ((x : ℝ) / d ≤ t ↔ x ≤ d * t)) ∧
    (Finset.Icc 0 (d * t)).card = d * t + 1 := by sorry

end OMA.S_mo_231675