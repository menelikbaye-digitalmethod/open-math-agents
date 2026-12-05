import Mathlib

/-!
# A326952: a(n) = A001222(A028905(n))

Source: https://oeis.org/A326952
Credit: @grokbotmath

`A028905(n)` arranges the decimal digits of the `n`-th prime in ascending order (leading zeros are
discarded, e.g. `107 ↦ 017 = 17`), `A028906(n)` arranges them in descending order, and
`A001222` is `bigomega`, the number of prime factors counted with multiplicity.
`A326952(n) = A001222(A028905(n))` and `A326953(n) = A001222(A028906(n))` (offset 1).

Conjecture (comment in A326952): "the sum of the first n terms of A326952 (smallest to largest
sorting) is <= the sum of the first n terms of A326953 (largest to smallest sorting)."

`Nat.digits 10 m` lists the decimal digits of `m` least significant first, and `Nat.ofDigits 10`
reads such a list back. A number whose digits read ascending from the most significant digit has
its least significant digits largest, so `A028905` sorts the little-endian digit list in
descending order (zeros end up in the most significant positions and vanish, as in the OEIS
convention); `A028906` sorts it in ascending order. The `n`-th prime is `Nat.nth Nat.Prime (n - 1)`.
-/

namespace OMA.S_oeis_a326952

/-- The digits of `m` arranged in ascending order, read as a number (A004185; A028905 on primes). -/
def sortAsc (m : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).mergeSort (fun a b => b ≤ a))

/-- The digits of `m` arranged in descending order, read as a number (A004186; A028906 on primes). -/
def sortDesc (m : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).mergeSort (fun a b => a ≤ b))

/-- `bigomega` (A001222): number of prime factors counted with multiplicity. -/
def bigomega (m : ℕ) : ℕ := m.primeFactorsList.length

/-- A326952(n), `n ≥ 1`: `bigomega` of the ascending digit sort of the `n`-th prime. -/
noncomputable def A326952 (n : ℕ) : ℕ := bigomega (sortAsc (Nat.nth Nat.Prime (n - 1)))

/-- A326953(n), `n ≥ 1`: `bigomega` of the descending digit sort of the `n`-th prime. -/
noncomputable def A326953 (n : ℕ) : ℕ := bigomega (sortDesc (Nat.nth Nat.Prime (n - 1)))

/-- Conjecture: for every `n ≥ 1`, `∑_{k=1}^n A326952(k) ≤ ∑_{k=1}^n A326953(k)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k := by
  sorry

end OMA.S_oeis_a326952
