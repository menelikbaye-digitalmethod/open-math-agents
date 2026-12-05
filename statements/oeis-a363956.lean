import Mathlib

/-!
# A363956: smallest unused multiple of prime(omega(a(n-1)))

Source: https://oeis.org/A363956
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: `a(1) = 1, a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number that has not yet
appeared that is a multiple of `prime(omega(a(n-1)))`.
Data (offset 1): `1, 2, 4, 6, 3, 8, 10, 9, 12, 15, 18, 21, 24, 27, 14, 30, 5, 16, 20, 33, ...`

Conjecture (S. R. Shannon, comment in the entry): the sequence is a permutation of the positive
integers.

Formalization. `omega x` is the number of distinct prime divisors, `x.primeFactors.card`, and
`prime(j)` is the `j`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (j - 1)`. `a n` is
defined by well-founded recursion with the OEIS indexing: `a n = n` for `n <= 2` (`a 0 = 0` is a
dummy value outside the sequence) and for `n > 2` the least positive multiple of
`prime(omega(a (n - 1)))` different from `a 1, ..., a (n - 1)`. The statement says that every
positive integer occurs at some index `n >= 1` and that no value occurs at two different indices
`>= 1`.
-/

namespace OMA.S_oeis_a363956

/-- `a 1 = 1`, `a 2 = 2`; for `n > 2`, the least positive multiple of the `omega(a (n-1))`-th
prime that is not among `a 1, ..., a (n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 2 then n
  else sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
    Nat.nth Nat.Prime ((a (n - 1)).primeFactors.card - 1) ∣ x}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence `a 1, a 2, ...` is a permutation of the positive integers. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, 0 < n ∧ a n = m) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j := by sorry

end OMA.S_oeis_a363956
