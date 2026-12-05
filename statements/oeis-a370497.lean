import Mathlib

/-!
# OEIS A370497: coprime terms with coprime sopfr and different Omega

Source: https://oeis.org/A370497
Credit: Sudharsan Rajendiran

A370497 is defined by `a(1) = 1` and, for `n > 1`, `a(n)` is the smallest unused positive number such
that `a(n)` is coprime to `a(n-1)`, `sopfr(a(n))` is coprime to `sopfr(a(n-1))`, and
`Omega(a(n)) ≠ Omega(a(n-1))`, where `sopfr(k)` is the sum of the primes dividing `k` with repetition
and `Omega(k)` is the number of prime factors of `k` with repetition. Scott R. Shannon (Feb 2024)
conjectured that the sequence is a permutation of the positive integers; we state that conjecture.

Conventions: `sopfr k` is the sum and `Omega k` the length of `Nat.primeFactorsList k`. With
`sopfr(1) = 0` the condition at `n = 2` cannot be met (`gcd(s, 0) = s`), while the entry has
`a(2) = 2`; so we seed the list with `a(1) = 1`, `a(2) = 2` and apply the rule for `n ≥ 3` (this
reproduces the b-file). The terms are built as a list, newest first; `a 0` is a placeholder outside the
offset, and the permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a370497

/-- `sopfr k`: the sum of the prime factors of `k`, with repetition. -/
def sopfr (k : ℕ) : ℕ := (Nat.primeFactorsList k).sum

/-- `Omega k`: the number of prime factors of `k`, with repetition. -/
def Omega (k : ℕ) : ℕ := (Nat.primeFactorsList k).length

/-- The next term given the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.headD 0) ∧
    Nat.Coprime (sopfr m) (sopfr (l.headD 0)) ∧ Omega m ≠ Omega (l.headD 0)}

/-- `terms k` = `[a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A370497(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a370497
