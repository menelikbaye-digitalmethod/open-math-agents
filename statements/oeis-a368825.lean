import Mathlib

/-!
# OEIS A368825: a(n) = powerfree part of a(n-1) + n

Source: https://oeis.org/A368825
Credit: Sudharsan Rajendiran

A368825 (offset 1): `a(1) = 1`; for `n > 1`, `a(n) = A055231(a(n-1) + n)`, where A055231(k) is the
powerfree part of `k`, the product of the primes that divide `k` only once
(1, 3, 6, 10, 15, 21, 7, 15, 3, 13, ...). The entry conjectures that the sequence contains all the
squarefree numbers (A005117). We state: every squarefree positive integer `m` equals `a(n)` for some
`n ≥ 1`.

Conventions: the powerfree part of `k` is the product of the primes `p` with
`k.factorization p = 1`; `a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a368825

/-- A055231(k): the product of the primes dividing `k` exactly once. -/
def pf (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors.filter (fun p => k.factorization p = 1), p

/-- A368825(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => pf (a (n + 1) + (n + 2))

theorem main : ∀ m : ℕ, 0 < m → Squarefree m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a368825
