import Mathlib

/-!
# OEIS A145053: n X n arrays with every 3 X 3 subblock summing to 2

Source: https://oeis.org/A145053
Credit: Sudharsan Rajendiran

A145053(n) (offset 3) is one third of the number of `n × n` arrays of nonnegative integers in
which every contiguous `3 × 3` subblock sums to `2`. David A. Corneth (Apr 15 2015) observed that
the second differences of `(a(3k), a(3k+1), a(3k+2))` and of `(a(3k+1), a(3k+2), a(3k+3))` appear to
be `48 * 9^(k-1)` (which would give `a(15) = 306435`). The entry writes the first triple as
`(a(3k), a(3k+1), a(3k+1))`, an evident typo: the data confirm the reading with `a(3k+2)`
(second differences `48, 48` for `k = 1`, `432, 432` for `k = 2`, `3888, 3888` for `k = 3`,
`34992` for `k = 4`). We state this reading for all `k ≥ 1`.

Conventions: an `n × n` array is `f : ℕ → ℕ → ℕ` vanishing outside `[0, n) × [0, n)`; the
`3 × 3` subblocks are those with top-left corner `(i, j)`, `i + 3 ≤ n`, `j + 3 ≤ n`. For `n ≥ 3`
every entry lies in such a subblock, so the set of arrays is finite. `a n` is the cardinality
divided by `3`, taken in `ℚ`; the second difference of `(x, y, z)` is `z - 2 y + x`.
-/

namespace OMA.S_oeis_a145053

/-- `f` is an `n × n` array of nonnegative integers (zero outside the square) in which every
contiguous `3 × 3` subblock sums to `2`. -/
def Good (n : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, (n ≤ i ∨ n ≤ j) → f i j = 0) ∧
    ∀ i j, i + 3 ≤ n → j + 3 ≤ n →
      ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, f (i + di) (j + dj) = 2

/-- A145053(n): one third of the number of such arrays. -/
noncomputable def a (n : ℕ) : ℚ := (Set.ncard {f : ℕ → ℕ → ℕ | Good n f} : ℚ) / 3

/-- Corneth's conjecture: both second differences equal `48 * 9^(k-1)` for every `k ≥ 1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    a (3 * k + 2) - 2 * a (3 * k + 1) + a (3 * k) = 48 * 9 ^ (k - 1) ∧
      a (3 * k + 3) - 2 * a (3 * k + 2) + a (3 * k + 1) = 48 * 9 ^ (k - 1) := by
  sorry

end OMA.S_oeis_a145053
