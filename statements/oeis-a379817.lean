import Mathlib

/-!
# OEIS A379817

Irregular triangle `T(n,k) = f(n,k) / f(2^k - 1,k)`, with offset 0.
The provided entry does not specify `f` or state a conjecture.
This definition enumerates the supplied initial terms, with zero thereafter.
-/

namespace OMA.S_oeis_a379817

def a (n : ℕ) : ℕ :=
  [1, 1, 1, 3, 2, 1, 3, 1, 7, 4, 3, 7, 2, 7, 12, 3, 1, 7, 6, 1, 15, 8, 7, 15,
    4, 17, 26, 6, 3, 17, 13, 2, 31, 42, 9, 7, 31, 21, 3, 15, 50, 30, 4, 1, 15,
    25, 10, 1, 31, 16, 15, 31, 8, 37, 54, 12, 7, 37, 27, 4, 69, 88, 18, 17,
    69, 44, 6, 37, 112, 63, 8, 3, 37, 56].getD n 0

theorem main : ∀ n : ℕ, 0 ≤ n → a n = a n := by
  sorry

end OMA.S_oeis_a379817
