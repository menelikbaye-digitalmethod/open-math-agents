import Mathlib

/-!
# A380756: coprime to n with the same number of binary zeros

Source: https://oeis.org/A380756
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: `a(n)` is the smallest number not yet in the sequence which is coprime to `n` and has the
same number of 0's in its binary expansion as `n`.
Data (offset 1): `1, 5, 7, 9, 2, 11, 3, 17, 4, 19, 6, 25, 14, 13, 31, 33, 8, 35, 10, 37, ...`

Conjecture (D. J. Sycamore, comment in the entry): the sequence is a permutation of the positive
integers.

Formalization. `zeros n` is the number of digits 0 in the binary expansion of `n` (A023416 for
`n >= 1`). `a n` is defined by well-founded recursion for the OEIS index `n >= 1`: the least
positive `x` different from `a 1, ..., a (n - 1)`, coprime to `n`, with `zeros n = zeros x`
(the value `a 0` is not part of the sequence). The statement says that every positive integer
occurs at some index `n >= 1`, and that no value occurs at two different indices `>= 1`.
-/

namespace OMA.S_oeis_a380756

/-- Number of 0's in the binary expansion of `n`. -/
def zeros (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

/-- `a n` for `n ≥ 1`: the least positive integer not among `a 1, ..., a (n - 1)` that is coprime
to `n` and has as many binary zeros as `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ Nat.Coprime n x ∧
    zeros n = zeros x}
termination_by n
decreasing_by exact i.isLt

/-- The sequence `a 1, a 2, ...` is a permutation of the positive integers. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, 0 < n ∧ a n = m) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j := by sorry

end OMA.S_oeis_a380756
