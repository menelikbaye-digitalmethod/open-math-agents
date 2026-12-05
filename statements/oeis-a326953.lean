import Mathlib

/-!
# OEIS A326953: bigomega of the primes with digits sorted in descending order

Source: https://oeis.org/A326953
Credit: Sudharsan Rajendiran

A326953(n) = A001222(A028906(n)), where A028906(n) is the `n`-th prime with its decimal digits
arranged in descending order and A001222 (bigomega) counts prime factors with multiplicity.
Similarly A326952(n) = A001222(A028905(n)) with the digits in ascending order (A028905; leading
zeros disappear, e.g. 101 gives 11). The entry conjectures: the sum of the first `n` terms of
A326953 is at least the sum of the first `n` terms of A326952 (true for the first 9592 terms).
We state this for all `n ≥ 1`.

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)`. `Nat.digits 10` is little-endian, so sorting
it with `(· ≤ ·)` and reading back with `Nat.ofDigits 10` gives the descending arrangement, and
sorting with `(· ≥ ·)` gives the ascending one (zeros become leading zeros and vanish).
`bigomega m = (Nat.primeFactorsList m).length`.
-/

namespace OMA.S_oeis_a326953

/-- Digits of `m` in descending order (A004186). -/
def desc (m : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).insertionSort (· ≤ ·))

/-- Digits of `m` in ascending order (A004185). -/
def asc (m : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).insertionSort (· ≥ ·))

/-- A001222: number of prime factors counted with multiplicity. -/
def bigomega (m : ℕ) : ℕ := (Nat.primeFactorsList m).length

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.range n, bigomega (asc (Nat.nth Nat.Prime i)) ≤
      ∑ i ∈ Finset.range n, bigomega (desc (Nat.nth Nat.Prime i)) := by
  sorry

end OMA.S_oeis_a326953
