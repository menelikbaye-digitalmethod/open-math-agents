import Mathlib

/-!
# OEIS A295838: prime pairs with a prescribed gap

Source: https://oeis.org/A295838
Credit: @gjervis-max

The OEIS entry starts at index 0. Its values append the printable ASCII byte 126 in base 256.
We read the displayed infinite sequence of primes as requiring infinitely many distinct
lower primes for each fixed term of A295838.
-/

namespace OMA.S_oeis_a295838

/-- The value of the largest string of `n` printable ASCII characters, read in base 256. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => 256 * a n + 126

/-- Each term of A295838 is the difference of infinitely many pairs of primes. -/
theorem main : ∀ n : ℕ, Set.Infinite {p : ℕ | p.Prime ∧ (p + a n).Prime} := by
  sorry

end OMA.S_oeis_a295838
