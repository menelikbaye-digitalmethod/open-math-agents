import Mathlib

/-!
# OEIS A387231: Least unused number sharing a factor with, or coprime to, the previous term

Source: https://oeis.org/A387231
Credit: Sudharsan Rajendiran

A387231: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive number that
shares a factor with `a(n-1)` if `a(n-1) > a(n-2)`, and that is coprime to `a(n-1)` if
`a(n-1) < a(n-2)`; offset 1, data `1, 2, 4, 6, 3, 5, 10, 8, 7, 9, ...`. Scott R. Shannon (Aug 2025)
conjectured that the sequence is a permutation of the positive integers, and observed that in the
first `100000` terms the fixed points are `1, 2, 8, 15, 32, 44, 50, 60, 90, 182, 198, 220`, adding
that it is likely no more exist. Both claims are stated, as a conjunction.

Conventions: the earlier terms are kept as a list, newest first, so `a(n-1)` is its head and `a(n-2)`
its second entry (terms are distinct, so the two cases are exhaustive); shares a factor means
`1 < gcd`. `next` is the `sInf` of the admissible candidates (nonempty: unused multiples of
`a(n-1)`, resp. unused primes not dividing it, qualify). The permutation property is
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a387231

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
      (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1))}

/-- The first `k + 2` terms of A387231, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A387231(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ n : ℕ, 1 ≤ n → a n = n →
      n ∈ ({1, 2, 8, 15, 32, 44, 50, 60, 90, 182, 198, 220} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a387231
