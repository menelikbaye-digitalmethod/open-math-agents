import Mathlib

/-!
# Common zeros of two complex functions

Source: https://mathoverflow.net/questions/381310

The question asks for a single scalar expression in the two function values whose vanishing
detects their common zeros. The proposed detector works for all complex functions, including the
case in the question where they have infinitely many common zeros.
-/

namespace OMA.S_mo_381310

/-- Squared lengths are real and nonnegative, so adding them cannot cancel a nonzero input. -/
def detector (z w : ℂ) : ℂ := ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ)

/-- The zero set of the detector is precisely the intersection of the two zero sets. -/
theorem main : ∀ f g : ℂ → ℂ,
    {x | detector (f x) (g x) = 0} = {x | f x = 0 ∧ g x = 0} := by
  sorry

end OMA.S_mo_381310
