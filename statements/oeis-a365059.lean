import Mathlib

/-!
# OEIS A365059: least unused multiple of the sum of distinct prime factors of the previous term

Source: https://oeis.org/A365059
Credit: Sudharsan Rajendiran

A365059: `a(1) = 2`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared
that is a multiple of A008472(a(n-1)), the sum of the distinct primes dividing `a(n-1)`. The OEIS
entry states the conjecture that the sequence is a permutation of the integers `≥ 2`; we state it as
`Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m}`.

Conventions: `sopf m = Sum_{p | m, p prime} p` (A008472). `terms k = [a(k+1), ..., a(1)]` (newest
first), `terms 0 = [2]`; `next l` is the least `m ≥ 1` not in `l` divisible by `sopf (head l)` (taken
as `sInf`; such `m` exist since there are infinitely many multiples). `a n = (terms n).reverse.getD (n - 1) 0`
for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a365059

/-- A008472: the sum of the distinct primes dividing `m`. -/
def sopf (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, p

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ sopf (l.headD 0) ∣ m}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A365059(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  sorry

end OMA.S_oeis_a365059
