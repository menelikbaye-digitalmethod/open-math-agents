import Mathlib

/-!
# OEIS A064224: products of two consecutive integers equal to products of k consecutive integers

Source: https://oeis.org/A064224
Credit: Sudharsan Rajendiran

A064224 lists the numbers having more than one representation as the product of consecutive
integers `> 1`. As recorded in the entry (T. D. Noe, Jul 29 2009), MacLeod and Barrodale studied
the equation `x(x+1)...(x+m-1) = y(y+1)...(y+n-1)` with `x > 1` and `y > 1`, and conjectured that
`(m, n) = (2, k)` has no solution for `k > 3`. We state this conjecture: for every `k ≥ 4`, there are
no integers `x, y > 1` with `x(x+1) = y(y+1)...(y+k-1)`.

Conventions: `x, y ∈ ℕ`; the product of `k` consecutive integers starting at `y` is
`∏ i ∈ Finset.range k, (y + i)`. (For `k = 3` there are solutions, e.g. `14 * 15 = 5 * 6 * 7`.)
-/

namespace OMA.S_oeis_a064224

theorem main :
    ∀ k : ℕ, 4 ≤ k → ∀ x y : ℕ, 1 < x → 1 < y →
      x * (x + 1) ≠ ∏ i ∈ Finset.range k, (y + i) := by
  sorry

end OMA.S_oeis_a064224
