import Mathlib

/-!
# OEIS A370502: least unused number with sopfr of difference equal to sopfr of sum

Source: https://oeis.org/A370502
Credit: Sudharsan Rajendiran

A370502 is defined by `a(1) = 1` and, for `n > 1`, `a(n)` is the smallest unused positive number such
that `sopfr(|a(n) - a(n-1)|) = sopfr(a(n) + a(n-1))`, where `sopfr(k)` is the sum of the primes dividing
`k`, with repetition. The entry (Scott R. Shannon, Feb 2024) states the conjecture that the sequence is a
permutation of the positive integers; we state that conjecture.

Conventions: `sopfr k` is the sum of `Nat.primeFactorsList k` (so `sopfr 1 = 0`); the absolute difference
of naturals is `Int.natAbs (m - h)`. The terms are built as a list, newest first; `a 0` is a placeholder
outside the offset, and the permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a370502

/-- `sopfr k`: the sum of the prime factors of `k`, with repetition. -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- The next term given the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    sopfr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))) = sopfr (m + l.headD 0)}

/-- `terms k` = `[a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A370502(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a370502
