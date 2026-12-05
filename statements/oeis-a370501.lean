import Mathlib

/-!
# OEIS A370501: least unused number sharing a factor with the previous term, with coprime sopfr

Source: https://oeis.org/A370501
Credit: Sudharsan Rajendiran

A370501: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive number such
that `a(n)` shares a factor with `a(n-1)` but `sopfr(a(n))` does not share a factor with
`sopfr(a(n-1))`, where `sopfr(k)` is the sum of the primes dividing `k`, with repetition.
The OEIS entry states that the sequence is conjectured to be a permutation of the positive
integers; this is what we state. (The remark that the fixed points are probably only
1, 2, 64, 114, 116, 132 is only called plausible and is not included.)

Conventions: `sopfr k` is the sum of `Nat.primeFactorsList k`. Sharing a factor means
`1 < Nat.gcd`, not sharing a factor means `Nat.gcd = 1`. `terms k` is the list
`[a(k+2), ..., a(2), a(1)]` (newest first), and `next l` is the least positive `m` not in `l` with
the required relation to the head of `l` (as an `sInf`; a valid `m` always exists, e.g. a suitable
multiple of the previous term). The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`
(offset 1; `a 0` is a junk value and plays no role).
-/

namespace OMA.S_oeis_a370501

/-- `sopfr k`: the sum of the primes dividing `k`, with repetition. -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- The next term after the terms in `l` (newest first): the least unused positive `m` sharing a
factor with the previous term whose `sopfr` is coprime to that of the previous term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
    Nat.gcd (sopfr m) (sopfr (l.headD 0)) = 1}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A370501(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a370501
