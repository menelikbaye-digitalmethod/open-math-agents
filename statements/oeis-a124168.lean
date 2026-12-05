import Mathlib

/-!
# OEIS A124168: common terms of distinct n-step Fibonacci sequences

Source: https://oeis.org/A124168
Credit: Sudharsan Rajendiran

A124168 is the union of all n-Fibonacci sequences `s(0) = ... = s(n-2) = 0`, `s(n-1) = 1` and
`s(k) = s(k-1) + ... + s(k-n)` for `k ≥ n`. Noe and Post conjectured that the only positive terms
common to two distinct n-step Fibonacci sequences are the powers of 2 that begin the sequences, together
with 13 (in the 2- and 3-step sequences) and 504 (in the 3- and 7-step sequences); the entry adds that
8 (in the 2- and 4-step sequences) should perhaps also be included.

Conventions: `nb n k` is the `k`-th term of the `n`-step Fibonacci sequence (`n ≥ 2`). The
`m`-step sequence begins `1, 1, 2, 4, ..., 2^(m-1)` (then `2^m - 1`), so for `2 ≤ m < n` the powers of
2 that begin both sequences are `2^e` with `e ≤ m - 1`. The value 8 lies in the 2-step (Fibonacci)
sequence and is one of the beginning powers of 2 of every `n`-step sequence with `n ≥ 4`; we list it as
the exception `m = 2`, `v = 8`. The conjecture is stated as: for `2 ≤ m < n`, every positive common
term `v` is one of these values.
-/

namespace OMA.S_oeis_a124168

/-- The `k`-th term of the `n`-step Fibonacci sequence: `0` for `k < n - 1`, `1` at `k = n - 1`,
and the sum of the previous `n` terms afterwards. -/
def nb (n : ℕ) (k : ℕ) : ℕ :=
  if k + 1 < n then 0
  else if k + 1 = n then 1
  else ∑ i : Fin n, nb n (k - 1 - i)
termination_by k
decreasing_by all_goals (have := i.isLt; omega)

/-- Conjecture (Noe and Post, with 8 added): a positive term common to the `m`-step and `n`-step
Fibonacci sequences (`2 ≤ m < n`) is a beginning power of 2 of both, or one of the exceptions
8 (`m = 2`), 13 (`m = 2`, `n = 3`) and 504 (`m = 3`, `n = 7`). -/
theorem main : ∀ m n v : ℕ, 2 ≤ m → m < n → 0 < v → (∃ i, nb m i = v) → (∃ j, nb n j = v) →
    (∃ e : ℕ, e + 1 ≤ m ∧ v = 2 ^ e) ∨ (m = 2 ∧ v = 8) ∨ (m = 2 ∧ n = 3 ∧ v = 13) ∨
      (m = 3 ∧ n = 7 ∧ v = 504) := by
  sorry

end OMA.S_oeis_a124168
