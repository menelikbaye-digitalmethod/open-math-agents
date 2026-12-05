import Mathlib

/-!
# OEIS A387682: a greedy sequence alternating between sharing factors and coprimality

Source: https://oeis.org/A387682
Credit: Sudharsan Rajendiran

A387682 (offset 1): `a(1) = 1`, `a(2) = 2`, `a(3) = 4`; for `n > 3`, `a(n)` is the smallest unused
positive number that shares a factor with `a(n-1)` and `a(n-2)` if `a(n-1) > a(n-2)`, else it is
coprime to `a(n-1)` and `a(n-2)` if `a(n-1) < a(n-2)`. The entry conjectures that the sequence is a
permutation of the positive numbers. We state this conjecture.

Conventions: the earlier terms are kept as a list, newest first; sharing a factor with `x` means
`1 < gcd m x`, being coprime means `gcd m x = 1`; unused means not among the earlier terms. Since the
terms are distinct, `a(n-1) ≠ a(n-2)`, so the `else` branch is exactly the case `a(n-1) < a(n-2)`.
The set used in `sInf` is always nonempty (multiples of `a(n-1) * a(n-2)`, resp. large primes), so
the definition is the intended one. The permutation property is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`;
`a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a387682

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.getD 1 0 < l.getD 0 0 then
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 0 0) ∧ 1 < Nat.gcd m (l.getD 1 0)}
  else
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.gcd m (l.getD 0 0) = 1 ∧ Nat.gcd m (l.getD 1 0) = 1}

/-- The first `k + 3` terms of A387682, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A387682(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a387682
