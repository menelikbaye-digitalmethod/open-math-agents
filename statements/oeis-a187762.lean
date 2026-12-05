import Mathlib

/-!
# OEIS A187762: Chains of 2n+1 consecutive primes whose final odd-length sums are all prime

Source: https://oeis.org/A187762
Credit: Sudharsan Rajendiran

A187762(n) (offset 0) is the smallest final prime in a chain of `2n + 1` consecutive primes such
that the sum of the last `1, 3, 5, ..., 2n + 1` terms of the chain is also a prime. The entry
conjectures that `a(n)` exists for all `n` (this may follow from the Green-Tao theorem, Dirichlet's
theorem and Dickson's conjecture). We state the existence of such a chain for every `n`.

Conventions: primes are indexed from `0` by `Nat.nth Nat.Prime`. A chain of `2n + 1` consecutive
primes ending at the prime of index `m` (with `2n ≤ m`) consists of the primes of indices
`m - 2n, ..., m`; the sum of its last `2j + 1` terms is
`∑ i ∈ Finset.range (2j + 1), Nat.nth Nat.Prime (m - i)`.
-/

namespace OMA.S_oeis_a187762

/-- The sum of the `t` consecutive primes ending at the prime of index `m`. -/
noncomputable def tailSum (m t : ℕ) : ℕ := ∑ i ∈ Finset.range t, Nat.nth Nat.Prime (m - i)

theorem main : ∀ n : ℕ, ∃ m : ℕ, 2 * n ≤ m ∧ ∀ j, j ≤ n → (tailSum m (2 * j + 1)).Prime := by
  sorry

end OMA.S_oeis_a187762
