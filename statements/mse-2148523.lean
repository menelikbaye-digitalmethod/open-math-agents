import Mathlib

/-!
# A factorial equal to a product of consecutive larger numbers

Source: https://math.stackexchange.com/questions/2148523
Credit: @jarrettbranch

The question: *Find all numbers whose factorial equals the product of (more than 1) consecutive
numbers greater than that number.* (Equivalent to the non-trivial case of `a! b! = c!`.) The known
example is `6! = 8 · 9 · 10` (from `6! 7! = 10!`).

Conventions:
* The product is `a (a+1) ⋯ (a+k-1)` with `a > n` and `k ≥ 2` factors.
* `main` states that `6` is the only such number (no other is known; a search for `n < 300` finds
  only `6`). A disproof gives another one.
-/

namespace OMA.S_mse_2148523

/-- The expected answer to mse-2148523: only `n = 6`. -/
theorem main : ∀ n a k : ℕ, n < a → 2 ≤ k → ∏ i ∈ Finset.range k, (a + i) = n.factorial → n = 6 := by
  sorry

end OMA.S_mse_2148523
