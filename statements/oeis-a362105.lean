import Mathlib

/-!
# OEIS A362105: record-slow numbers in the Sisyphus sequence A350877

Source: https://oeis.org/A362105
Credit: Sudharsan Rajendiran

The Sisyphus sequence A350877 starts with `a(1) = 1` and is extended with `a(n)/2` when `a(n)` is
even, otherwise with `a(n) +` the smallest prime not yet added. A362105 lists the numbers that take
a record number of steps to appear in it. The OEIS entry states the conjecture that every number
will eventually appear in A350877. We state: every `m ≥ 1` equals `a(n)` for some `n ≥ 1`.

Conventions: the smallest prime not yet added is the `c`-th prime (0-indexed `Nat.nth Nat.Prime c`)
where `c` is the number of odd steps so far, since primes are added in increasing order. The state
`st k = (a(k+1), c)` evolves by `st 0 = (1, 0)` and `st (k+1) = (x / 2, c)` if `x` is even, else
`(x + Nat.nth Nat.Prime c, c + 1)`; `a n = (st (n - 1)).1` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a362105

/-- The state after `k` steps: the term `a(k+1)` and the number of primes added so far. -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    if Even (st k).1 then ((st k).1 / 2, (st k).2)
    else ((st k).1 + Nat.nth Nat.Prime (st k).2, (st k).2 + 1)

/-- The Sisyphus sequence A350877(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (st (n - 1)).1

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a362105
