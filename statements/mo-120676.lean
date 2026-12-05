import Mathlib

/-!
# A diameter-perimeter-area bound

This formalizes the algebraic deduction stated in the question: if the
perimeter is at least twice the diameter and the area is at most π/4 times
the diameter squared, then the displayed inequality holds with constant
4ε/π. The geometric premises are assumptions here.

Source: https://mathoverflow.net/questions/120676
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_120676

theorem main : ∀ d p A ε : ℝ, 0 ≤ d → 0 ≤ ε → 2 * d ≤ p →
    4 / Real.pi * A ≤ d ^ 2 →
    (4 * ε / Real.pi) * A ≤ d * (p - (2 - ε) * d) := by sorry

end OMA.S_mo_120676