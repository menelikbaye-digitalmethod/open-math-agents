import Mathlib

/-!
# OEIS A380739: same binary weight, common factor, smallest unused

Source: https://oeis.org/A380739
Credit: Sudharsan Rajendiran

A380739 (offset 1): for `n = 2^k` (`k ≥ 0`), `a(n) = n`. Otherwise `a(n) ≠ n` is the smallest number
not yet in the sequence having the same binary weight as `n` and such that `gcd(n, a(n)) > 1`.
The entry states that the sequence is conjectured to be a permutation of the natural numbers
(positive integers); we state this conjecture.

Conventions: the binary weight of `v` is `(Nat.digits 2 v).sum` (the number of 1 bits).
`terms k` is the list `[a k, ..., a 1]` (newest first), `terms 0 = []`, and `next n l` is the
term at index `n` given the earlier terms `l`. `a n = (terms n).headD 0` for `n ≥ 1`; `a 0` is a junk
value outside the offset.
-/

namespace OMA.S_oeis_a380739

/-- The binary weight (number of 1 bits). -/
def wt (v : ℕ) : ℕ := (Nat.digits 2 v).sum

open Classical in
/-- The term at index `n`, given the earlier terms `l`. -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  if ∃ k : ℕ, n = 2 ^ k then n
  else sInf {v | v ∉ l ∧ v ≠ n ∧ wt v = wt n ∧ 1 < Nat.gcd n v}

/-- `terms k = [a k, ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => next (k + 1) (terms k) :: terms k

/-- A380739(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a380739
