import Mathlib

/-!
# OEIS A379248: shares a factor with the previous term, but no prime with the same exponent

Source: https://oeis.org/A379248
Credit: Sudharsan Rajendiran

A379248 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive
number that shares a factor with `a(n-1)` while no exponent of each distinct prime factor of `a(n)`
is the same as the exponent of the same prime factor of `a(n-1)` (1, 2, 4, 6, 8, 10, 12, 9, 3, ...).
The entry conjectures that the sequence is a permutation of the positive integers. We state this.

Conventions: as in the programs of the entry, the exponent condition means that there is no prime
`p` dividing `a(n-1)` with the same exponent in `a(n)` and `a(n-1)` (primes not dividing `a(n)`
have exponent 0, so only common primes matter); sharing a factor means `1 < gcd`. Earlier terms are
kept as a list, newest first; the set in `sInf` is nonempty (multiply a large unused prime by the
square of `a(n-1)`). The permutation property is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`;
`a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a379248

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    ∀ p ∈ (l.headD 0).primeFactors, m.factorization p ≠ (l.headD 0).factorization p}

/-- The first `k + 2` terms of A379248, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A379248(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a379248
