import Mathlib
/-! # Traveling-salesman tour of four rectangle vertices
For the four vertices of a nondegenerate rectangle, its perimeter tour is
strictly shorter than either tour containing both diagonals. Thus every
shortest tour follows the perimeter and has four right angles. This is a
four-point example for the tour-angle question.
Source: https://mathoverflow.net/questions/266152
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_266152
theorem main : ∀ a b : ℝ, 0 < a → 0 < b →
  2*a+2*b < 2*a+2*Real.sqrt (a^2+b^2) ∧
  2*a+2*b < 2*b+2*Real.sqrt (a^2+b^2) := by sorry
end OMA.S_mo_266152