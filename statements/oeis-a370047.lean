import Mathlib

/-!
# OEIS A370047: Smallest unused number sharing a factor with a(n-1), with sopfr also sharing a factor

Source: https://oeis.org/A370047
Credit: Sudharsan Rajendiran

A370047 (offset 1): `a(1) = 1`; `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused number
such that `a(n)` shares a factor with `a(n-1)` and `sopfr(a(n))` shares a factor with
`sopfr(a(n-1))`, where `sopfr(k)` is the sum of the primes dividing `k`, with repetition. The OEIS
entry states that the sequence is conjectured to be a permutation of the positive numbers.

Conventions: candidates are positive integers; `sopfr k = (Nat.primeFactorsList k).sum`; sharing
a factor is `1 < Nat.gcd`. For `n > 2` the previous term is at least 2, so the set of admissible
candidates is nonempty (it contains all large powers of `a(n-1)`), and the next term is taken as
its `sInf`. `terms k` lists the first `k + 2` terms, newest first. A permutation of the positive
integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a370047

/-- `sopfr k`: the sum of the primes dividing `k`, with repetition (A001414). -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getD 0 0) ∧
    1 < Nat.gcd (sopfr k) (sopfr (l.getD 0 0))}

/-- The first `k + 2` terms of A370047, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A370047(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a370047
