import Mathlib

/-!
# A065204: first EKG term with exactly n distinct prime factors

Source: https://oeis.org/A065204

A065204(n) is the least `m` such that A065203(m) = n, where A065203(m) is the number of distinct
primes dividing A064413(m) and A064413 is the EKG sequence: `a(1) = 1`, `a(2) = 2`, and for
`n ≥ 3`, `a(n)` is the smallest positive integer not already in the sequence that shares a factor
(`gcd > 1`) with `a(n-1)`.

The entry records one conjecture: A064413(A065204(n)) = A002110(n), i.e. for every `n ≥ 1` the
first term of the EKG sequence having exactly `n` distinct prime factors is the primorial
`p_1 p_2 ... p_n` (product of the first `n` primes). Lagarias, Rains and Sloane proved the EKG
sequence is a permutation of the positive integers, so such a first term exists for every `n`;
the conjecture is that it equals the primorial. It is open (checked only numerically).

Reading of the source:
* The listed terms 1, 3, 22, 191, ... are the 1-indexed positions minus one (in the 1-indexed EKG
  sequence the first terms with 1, 2, 3 distinct prime factors are `a(2) = 2`, `a(4) = 6`,
  `a(23) = 30`), so the data use a 0-indexed EKG sequence. The conjecture does not depend on this
  indexing, and we state it index-free: whenever `a(m)` (1-indexed, `m ≥ 1`) has exactly `n`
  distinct prime factors and no earlier term `a(j)`, `1 ≤ j < m`, does, then `a(m)` is the
  product of the first `n` primes.
* `terms n` is the list `[a(n), a(n-1), ..., a(1)]`, most recent first; the next term is the
  infimum of the admissible values (one always exists, e.g. a large multiple of `a(n-1)`). This is
  the same definition as in the merged statement `oeis-a152458`.
* The `n`-th prime (0-indexed) is `Nat.nth Nat.Prime`, so the primorial A002110(n) is
  `∏ i < n, Nat.nth Nat.Prime i`. (Mathlib's `primorial n` is the product of the primes `≤ n`,
  a different indexing, so it is not used.)
-/

namespace OMA.S_oeis_a065204

/-- The first `n` terms of the EKG sequence, most recent first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [2, 1]
  | n + 3 =>
    sInf {m : ℕ | 0 < m ∧ m ∉ terms (n + 2) ∧ 1 < Nat.gcd m ((terms (n + 2)).headD 0)} ::
      terms (n + 2)

/-- A064413(k), the `k`-th term of the EKG sequence (for `k ≥ 1`). -/
noncomputable def ekg (k : ℕ) : ℕ := (terms k).headD 0

/-- A002110(n): the product of the first `n` primes. -/
noncomputable def primorialFirst (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

theorem main : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (ekg m).primeFactors.card = n →
    (∀ j : ℕ, 1 ≤ j → j < m → (ekg j).primeFactors.card ≠ n) →
    ekg m = primorialFirst n := by
  sorry

end OMA.S_oeis_a065204
