import Mathlib
/-! # Smoothness in von Neumann algebra of measurable functions
https://mathoverflow.net/questions/261457

For momentum on the real line conjugation acts on symbols by translation.
The almost-everywhere inequality expresses the unit closed ball of the multiplier norm.
-/
namespace OMA.S_mo_261457
open MeasureTheory
open scoped ContDiff
 theorem main : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ MemLp f ⊤ volume ∧
    ∀ t : ℝ, t ≠ 0 → ¬ (∀ᵐ x : ℝ ∂volume, ‖f (x+t) - f x‖ ≤ 1) := by sorry
end OMA.S_mo_261457
