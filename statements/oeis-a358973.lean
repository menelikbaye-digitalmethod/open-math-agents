import Mathlib

/-!
# A358973: Numbers of the form m + omega(m) with m a positive integer.

Source: https://oeis.org/A358973
Credit: @quenzburn

Formula of A358973: *Kucheriaviy proves that a(n) << n log log n and conjectures that
a(n) ≍ n, that is, these numbers have positive lower density.*

Reference: P. Kucheriaviy, On numbers not representable as n + w(n), arXiv:2203.12006 [math.NT]
(2022). The paper treats every additive nonnegative integer-valued w equal to 1 on the primes,
w = omega among them. Its Theorem 1 gives a lower bound for the count of non-representable
numbers, and the paper deduces from it (with its Proposition 1) that the count G(N) of
representable numbers up to N satisfies G(N) >> N / log log N, which is a(n) << n log log n.

Conventions:
* omega(m) is the number of distinct prime factors of m (A001221): `numPrimeFactors m`, that is `m.primeFactors.card`,
  with omega(1) = 0.
* m ranges over the positive integers. The terms, in increasing order, are
  1, 3, 4, 5, 6, 8, 9, 10, 12, ... and a(n) is the n-th of them with the offset of the entry,
  a(1) = 1: `a n = Nat.nth IsTerm (n - 1)`.
* a(n) << n log log n is read as: there is a constant C such that a(n) <= C n log log n for all
  sufficiently large n (log log n is not positive for n <= 2).
* `main` states the bound proved by Kucheriaviy. The conjecture a(n) ≍ n is open and not stated
  here.
-/

namespace OMA.S_oeis_a358973

/-- The number of distinct prime factors of `m` (A001221). -/
def numPrimeFactors (m : ℕ) : ℕ := m.primeFactors.card

/-- `t` is a term of A358973: `t = m + numPrimeFactors m` for some positive integer `m`. -/
def IsTerm (t : ℕ) : Prop := ∃ m : ℕ, 0 < m ∧ t = m + numPrimeFactors m

/-- The `n`-th term of A358973, with the offset of the entry (`a 1 = 1`). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- Kucheriaviy (2022): `a n ≪ n log log n`. -/
theorem main : ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
    (a n : ℝ) ≤ C * n * Real.log (Real.log n) := by
  sorry

end OMA.S_oeis_a358973
