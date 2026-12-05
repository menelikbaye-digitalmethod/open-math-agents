import Mathlib

/-!
# A350053: a(n) = (2^(3*n + 3 + (-1)^n) - (6 + (-1)^n))/9, for n >= 1.

Source: https://oeis.org/A350053
Credit: @ceejcake

Conjecture (Ralf Stephan, Jun 18 2025, OEIS A350053), quoted from the entry:
Sorted set of all A385109(A198584(i)), i>0 (conjectured but easy to see).

The two sequences in the conjecture, with the names of their entries:
* A198584: Odd numbers producing exactly 3 odd numbers under the Collatz (3x+1) iterations.
* A385109: If n is 5 (mod 8) then apply n = (n-1)/4 until the result is not equivalent
  5 (mod 8); otherwise a(n) = n.

Formalization notes:
* `collatz` is the Collatz map: `m ↦ m / 2` for even `m`, `m ↦ 3 * m + 1` for odd `m`.
* `x ∈ A198584` means: `x` is odd, its Collatz trajectory reaches `1`, and if `k` is the first
  step with `collatz^[k] x = 1`, then exactly three of the terms
  `x, collatz x, ..., collatz^[k] x` are odd. Example from the entry: the trajectory
  `113, 340, 170, 85, 256, 128, ..., 2, 1` has the odd terms `113, 85, 1`. The terms
  `A198584(i)`, `i > 0`, are exactly the members of this set.
* `A385109` is the entry's process, written as a recursion on `n` (it terminates since
  `(n - 1) / 4 < n` for `n ≥ 1`).
* `a n` is the entry's formula, computed in `ℚ` (the exponent `3 * n + 3 + (-1) ^ n` is an
  integer); the offset is `1`. First values: `3, 113, 227, 7281, 14563`.
* The sorted set of the values `A385109 x`, `x ∈ A198584`, is the sequence `a 1, a 2, ...`
  exactly when that set equals `{a n : n ≥ 1}` and `a` is strictly increasing on `n ≥ 1`.
  The statement claims both.
-/

namespace OMA.S_oeis_a350053

/-- The Collatz map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- A198584: odd numbers producing exactly 3 odd numbers under the Collatz iterations. -/
def A198584 : Set ℕ :=
  {x | x % 2 = 1 ∧ ∃ k : ℕ, collatz^[k] x = 1 ∧ (∀ i < k, collatz^[i] x ≠ 1) ∧
    ((Finset.range (k + 1)).filter (fun i => collatz^[i] x % 2 = 1)).card = 3}

/-- A385109: while `n` is `5 (mod 8)`, replace `n` by `(n - 1) / 4`. -/
def A385109 (n : ℕ) : ℕ :=
  if n % 8 = 5 then A385109 ((n - 1) / 4) else n
decreasing_by omega

/-- A350053: `a n = (2 ^ (3 * n + 3 + (-1) ^ n) - (6 + (-1) ^ n)) / 9`. -/
def a (n : ℕ) : ℚ :=
  ((2 : ℚ) ^ (3 * (n : ℤ) + 3 + (-1) ^ n) - (6 + (-1) ^ n)) / 9

/-- OEIS A350053 conjecture (Ralf Stephan): the sorted set of all `A385109 (A198584 i)`,
`i > 0`, is `a 1, a 2, a 3, ...`. -/
theorem main :
    {y : ℚ | ∃ x ∈ A198584, (A385109 x : ℚ) = y} = {y : ℚ | ∃ n : ℕ, 1 ≤ n ∧ a n = y} ∧
      ∀ n : ℕ, 1 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a350053
