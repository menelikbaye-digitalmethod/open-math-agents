import Mathlib

/-!
# Simultaneously using the real and 2-adic norms

Source: https://mathoverflow.net/questions/202645
Credit: @zarnab222-dev

The question says the linchpin of the binary division arguments in Modern Computer Arithmetic is
that no nonzero integer satisfies (real absolute value of x) * (2-adic absolute value of x) < 1.
This states exactly that: for every nonzero integer x, the product of the real absolute value
of x and its 2-adic norm (Mathlib padicNorm 2, normalised so that the norm of 2 is 1/2) is at
least 1.
-/

namespace OMA.S_mo_202645

theorem main : ∀ x : ℤ, x ≠ 0 → ¬ (|(x : ℚ)| * padicNorm 2 (x : ℚ) < 1) := by
  sorry

end OMA.S_mo_202645
