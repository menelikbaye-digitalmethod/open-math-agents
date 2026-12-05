import Mathlib

/-!
# OEIS A309655: sum of the first n primes minus the following consecutive primes

Source: https://oeis.org/A309655
Credit: Sudharsan Rajendiran

A309655 (offset 0): `a(n)` is the smallest possible nonnegative difference between the sum of the
first `n` primes (A007504) and the sum of any number of the directly following consecutive primes
`prime(n+1), prime(n+2), ...`. Bob Andriesse conjectured (Oct 07 2020) that `a(0) = 0`, `a(2) = 0`
and `a(532) = 0` are the only zeros of the sequence.

Conventions: `Nat.nth Nat.Prime i` is the `(i+1)`-th prime (0-indexed, so it is `2` for `i = 0`).
`S n = Sum_{i < n} prime(i+1)` is the sum of the first `n` primes and
`F n m = Sum_{i < m} prime(n+1+i)` the sum of the `m ≥ 0` primes directly following them (`m = 0`
gives the empty sum, as in the data: `a(1) = 2`). Then `a n` is the least `d` with
`F n m + d = S n` for some `m`.
-/

namespace OMA.S_oeis_a309655

/-- The sum of the first `n` primes. -/
noncomputable def S (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The sum of the `m` primes directly following the first `n` primes. -/
noncomputable def F (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, Nat.nth Nat.Prime (n + i)

/-- A309655(n): the smallest nonnegative difference `S n - F n m`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ m : ℕ, F n m + d = S n}

theorem main : ∀ n : ℕ, a n = 0 ↔ n ∈ ({0, 2, 532} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a309655
