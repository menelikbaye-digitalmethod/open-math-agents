import Mathlib

/-!
# OEIS A072251: (3*a(n)+1)/2^(2*n + 1) = 23-6*n.

Source: https://oeis.org/A072251

OEIS: "Related to the Collatz conjecture."
-/

namespace OMA.S_oeis_a072251

/-- The terms of A072251. -/
def a (n : ℕ) : ℤ := ((23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) - 1) / 3

theorem main : ∀ n : ℕ, 3 * a n + 1 = (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_oeis_a072251
