import Mathlib

/-!
# OEIS A380494: least unused multiple of (digit sum of previous term) + 1

Source: https://oeis.org/A380494
Credit: Sudharsan Rajendiran

A380494 (offset 1): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive integer not yet in the
sequence which is divisible by `A007953(a(n-1)) + 1`, where A007953 is the sum of the decimal digits
(1, 2, 3, ..., 10, 12, 16, 24, 14, ...). The entry conjectures that the sequence is a permutation of
the natural numbers, with primes in order. We state both parts: `a` is a bijection from the indices
`n ≥ 1` onto the positive integers, and the primes occur in increasing order.

Conventions: the digit sum is `(Nat.digits 10 x).sum`; earlier terms are kept as a list, newest
first; `a 0 = 0` is a placeholder outside the offset. Primes in order means: if `1 ≤ i < j` and
`a i`, `a j` are both prime then `a i < a j`.
-/

namespace OMA.S_oeis_a380494

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ((Nat.digits 10 (l.headD 0)).sum + 1) ∣ m}

/-- The first `k + 1` terms of A380494, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A380494(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j) := by
  sorry

end OMA.S_oeis_a380494
