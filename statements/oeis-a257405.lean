import Mathlib

/-!
# OEIS A257405: primes fixed, otherwise least unused number sharing a factor with the previous term

Source: https://oeis.org/A257405
Credit: Sudharsan Rajendiran

A257405: for `n = 1` or `n` prime, `a(n) = n`; otherwise `a(n)` is the smallest number not already
used which shares a factor with `a(n-1)` (offset 1; data 1, 2, 3, 6, 5, 10, 7, 14, 4, 8, 11, 22, ...).
The entry notes that the sequence contains all even numbers and conjectures that it is a
permutation of the positive integers.

Conventions: `terms k` is the list `[a(1), ..., a(k+1)]` in index order; `step n L` computes `a(n)`
from the list `L` of earlier terms (a positive `m` not in `L` with `gcd(m, a(n-1)) > 1`). The
permutation conjecture is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; `a 0` is junk and excluded.
-/

namespace OMA.S_oeis_a257405

/-- `a(n)` computed from the list `L = [a(1), ..., a(n-1)]`. -/
noncomputable def step (n : ℕ) (L : List ℕ) : ℕ :=
  if n.Prime then n else sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getLastD 1)}

/-- `terms k = [a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [step (k + 2) (terms k)]

/-- A257405(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a257405
