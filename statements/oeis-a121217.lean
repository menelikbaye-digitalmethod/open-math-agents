import Mathlib

/-!
# A121217: smallest unused number not coprime to the term two places back

Source: https://oeis.org/A121217
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: `a(1)=1, a(2)=2, a(3)=3`; for `n > 3`, `a(n)` is the smallest positive integer which does
not occur earlier in the sequence and which is not coprime to `a(n-2)`.
Data (offset 1): `1, 2, 3, 4, 6, 8, 9, 10, 12, 5, 14, 15, 7, 18, 21, 16, 24, 20, 22, 25, 11, ...`

Conjecture (R. Zumkeller, Apr 05 2015, comment in the entry): this is a permutation of the
positive integers.

Formalization. `a n` is defined by well-founded recursion with the OEIS indexing (`n >= 1`):
`a n = n` for `n <= 3` (so `a 0 = 0` is a dummy value outside the sequence), and for `n > 3` it
is the least positive `x` different from `a 1, ..., a (n - 1)` with `gcd(x, a (n - 2)) > 1`. The
statement says that every positive integer occurs at some index `n >= 1` and that no value occurs
at two different indices `>= 1`.
-/

namespace OMA.S_oeis_a121217

/-- `a 1 = 1`, `a 2 = 2`, `a 3 = 3`; for `n > 3`, the least positive integer not among
`a 1, ..., a (n - 1)` and not coprime to `a (n - 2)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 3 then n
  else sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ 1 < Nat.gcd x (a (n - 2))}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence `a 1, a 2, ...` is a permutation of the positive integers. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, 0 < n ∧ a n = m) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j := by sorry

end OMA.S_oeis_a121217
