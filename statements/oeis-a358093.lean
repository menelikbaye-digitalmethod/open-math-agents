import Mathlib

/-!
# OEIS A358093: Least unused m with rad(m) = rad(rad(a(n-1)) + rad(a(n-2)))

Source: https://oeis.org/A358093
Credit: Sudharsan Rajendiran

A358093 (offset 1): `a(n) = n` for `1 <= n <= 2`; thereafter `a(n)` is the least unused `m` such
that `rad(m) = rad(rad(a(n-1)) + rad(a(n-2)))`, where `rad(m) = A007947(m)` is the squarefree kernel.
The OEIS entry conjectures that the sequence is a permutation of the positive integers.

Conventions: `rad m` is the product of the distinct prime factors of `m` (`rad 1 = 1`). Unused means
not among the earlier terms; we also require `m > 0`. The admissible set is always nonempty (it
contains all large enough powers of the target kernel), and the next term is its `sInf`.
`terms k` lists the first `k + 2` terms, newest first. A permutation of the positive integers is
stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a358093

/-- The squarefree kernel A007947: the product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    rad m = rad (rad (l.headD 0) + rad (l.tail.headD 0))}

/-- The first `k + 2` terms of A358093, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358093(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a358093
