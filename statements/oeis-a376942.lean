import Mathlib

/-!
# OEIS A376942: all rows have finite length

Source: https://oeis.org/A376942
Credit: @max-otc

Row n is the lexicographically earliest sequence of positive integers a(n,1), a(n,2), ... with
Sum_{m=n..n+k-1} 1/(m*a(n,m-n+1)) <= 1. This is the greedy choice: at each step take the least
a with the partial sum still <= 1, i.e. a = ceil(1/(m*r)) where r is the remaining amount.
The claim: for every n >= 1 the row is finite, i.e. the remainder reaches exactly 0 after finitely many steps.
Conventions: n starts at 1; the remainder is tracked in ℚ, and once it is 0 the row has ended.
-/

namespace OMA.S_oeis_a376942

/-- Remainder `1 - Sum` of row `n` after `k` greedy terms; the (k+1)-th term (at denominator
index `n+k`) is `⌈1/((n+k) * rem)⌉`. -/
def rem (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => rem n k - 1 / (((n : ℚ) + k) * (⌈1 / (((n : ℚ) + k) * rem n k)⌉₊ : ℚ))

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, rem n k = 0 := by
  sorry

end OMA.S_oeis_a376942
