import Mathlib

/-!
# OEIS A221218: maximal term of a semiprime-reduced Fibonacci-like sequence

Source: https://oeis.org/A221218
Credit: Sudharsan Rajendiran

Let the sequence `B_n = (b_m)` be defined by `b_1 = prime(n)`, `b_2 = prime(n+1)` and, for `m ≥ 3`,
`b_m = b_(m-2) + b_(m-1)` if that sum is not a semiprime, and otherwise `b_m` is the least prime
divisor of `b_(m-2) + b_(m-1)`. A221218(n), `n ≥ 1`, is the maximal term of `B_n`, or `0` if `B_n` is
unbounded. Vladimir Shevelev conjectured (Feb 2013) that all `a(n) ≥ 570` and that all sequences
`B_n` are eventually periodic. We state both, as a conjunction, for every `n ≥ 1`.

Conventions: `prime(n)` (1-indexed) is `Nat.nth Nat.Prime (n - 1)`; a semiprime is a number with
exactly two prime factors counted with multiplicity (`s.primeFactorsList.length = 2`). The pair
`st n m = (b_(m+1), b_(m+2))` is iterated, and `b n m = b_(m+1)` (0-indexed).
-/

namespace OMA.S_oeis_a221218

/-- The rule for a new term from the sum `s` of the two previous terms. -/
def f (s : ℕ) : ℕ := if s.primeFactorsList.length = 2 then s.minFac else s

/-- `st n m = (b_(m+1), b_(m+2))` for the sequence `B_n`. -/
noncomputable def st (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (Nat.nth Nat.Prime (n - 1), Nat.nth Nat.Prime n)
  | m + 1 => ((st n m).2, f ((st n m).1 + (st n m).2))

/-- `b n m` is the term `b_(m+1)` of `B_n` (0-indexed). -/
noncomputable def b (n m : ℕ) : ℕ := (st n m).1

open Classical in
/-- A221218(n): the maximal term of `B_n`, or `0` if `B_n` is unbounded. -/
noncomputable def a (n : ℕ) : ℕ :=
  if BddAbove (Set.range (b n)) then sSup (Set.range (b n)) else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    570 ≤ a n ∧ ∃ N p : ℕ, 0 < p ∧ ∀ m ≥ N, b n (m + p) = b n m := by
  sorry

end OMA.S_oeis_a221218
