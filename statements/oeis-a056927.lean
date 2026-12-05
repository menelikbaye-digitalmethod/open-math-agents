import Mathlib

/-!
# OEIS A056927: difference between `n²` and the largest prime less than `n²`

Source: https://oeis.org/A056927
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = n² - p`, where `p` is the largest prime less than `n²` (offset 2: the sequence starts
`a(2) = 4 - 3 = 1`, `a(3) = 9 - 7 = 2`, `a(4) = 16 - 13 = 3`, …). The entry notes that
Legendre's conjecture (still open), that there is always a prime between `m²` and `(m+1)²`, is
equivalent to the conjecture that `a(n) < 2n - 1` for all `n > 1`.

Conventions:
* The largest prime less than `n²` is `Nat.findGreatest Nat.Prime (n ^ 2 - 1)`, the largest
  prime `≤ n² - 1`. For `n ≥ 2` a prime below `n²` exists (`2 < 4 ≤ n²`), so this is the
  intended value and the natural-number subtraction in `a` does not truncate.
* `a(n) < 2n - 1` says the largest prime below `n²` exceeds `n² - 2n + 1 = (n - 1)²`, i.e.
  there is a prime strictly between `(n - 1)²` and `n²`: Legendre's conjecture for `m = n - 1`.
-/

namespace OMA.S_oeis_a056927

/-- The largest prime less than `m` (meaningful for `m ≥ 3`). -/
def largestPrimeBelow (m : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (m - 1)

/-- A056927: `a(n) = n² - (largest prime less than n²)`. -/
def a (n : ℕ) : ℕ :=
  n ^ 2 - largestPrimeBelow (n ^ 2)

/-- The conjecture stated in the entry: `a(n) < 2n - 1` for all `n > 1` (equivalent to
Legendre's conjecture). -/
theorem main : ∀ n : ℕ, 1 < n → a n < 2 * n - 1 := by
  sorry

end OMA.S_oeis_a056927
