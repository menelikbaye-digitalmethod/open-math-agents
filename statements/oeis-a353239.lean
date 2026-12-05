import Mathlib

/-!
# A353239: a common factor with exactly one of the two previous terms

Source: https://oeis.org/A353239
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: lexicographically earliest infinite sequence of distinct positive numbers such that `a(n)`
has either a common factor with `a(n-1)` but not with `a(n-2)`, or with `a(n-2)` but not with
`a(n-1)`.
Data (offset 1): `1, 2, 3, 4, 9, 8, 10, 5, 6, 14, 7, 12, 15, 16, 21, 20, 22, 11, 18, 26, ...`

Reading choices, all taken from the entry itself.
* The data, the examples and the program start with `1, 2, 3` and apply the rule from the fourth
  term on (`a(4) = 4` is the first example); the name says `n > 2`, but no number has a common
  factor with `a(1) = 1`, and `a(3) = 3` is coprime to `a(2) = 2`.
* The entry adds a rule so that the sequence is infinite: `a(n)` cannot have the same set of
  prime divisors as `a(n-1)` (if it had, every later candidate would share a factor with both of
  the last two terms or with neither). With this rule a candidate always exists, so the
  lexicographically earliest infinite sequence is the greedy one below.

`a n` is defined by well-founded recursion with the OEIS indexing (`n >= 1`): `a n = n` for
`n <= 3` (`a 0 = 0` is a dummy value outside the sequence), and for `n > 3` it is the least
positive `x` different from `a 1, ..., a (n - 1)` that has a common factor with exactly one of
`a (n - 1)`, `a (n - 2)` and whose set of prime divisors differs from that of `a (n - 1)`.
A direct simulation of this definition reproduces the 76 terms of the OEIS data.

Conjecture (comment in the entry): the sequence is a permutation of the positive integers.
The statement says that every positive integer occurs at some index `n >= 1` and that no value
occurs at two different indices `>= 1`.
-/

namespace OMA.S_oeis_a353239

/-- `a 1 = 1`, `a 2 = 2`, `a 3 = 3`; for `n > 3`, the least positive integer not among
`a 1, ..., a (n - 1)` that has a common factor with exactly one of `a (n - 1)` and `a (n - 2)`
and whose set of prime divisors is not that of `a (n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 3 then n
  else sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
      ((1 < Nat.gcd x (a (n - 1))) ↔ ¬ (1 < Nat.gcd x (a (n - 2)))) ∧
      x.primeFactors ≠ (a (n - 1)).primeFactors}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence `a 1, a 2, ...` is a permutation of the positive integers. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, 0 < n ∧ a n = m) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j := by sorry

end OMA.S_oeis_a353239
