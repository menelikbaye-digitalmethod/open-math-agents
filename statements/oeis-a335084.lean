import Mathlib

/-!
# The isospectral chain conjecture

Source: https://oeis.org/A335084
Credit: @harryxo

Isospectral Chain Conjecture: There exist isospectral chains of any positive length.

Formalization notes:
* A spectral basis is the set of least nonnegative representatives of the coordinate
  idempotents under the Chinese remainder decomposition into maximal prime powers.
* The same finite set is a spectral basis for each member of the chain.
* The equality of the scaled members and the equation for the spectral sum express
  respectively the defining divisibility condition and the index of each member.
* The conjecture concerns chains of arbitrary positive length. The length-five
  maximality condition in the sequence title describes the listed examples.
-/

namespace OMA.S_oeis_a335084

open scoped BigOperators

/-- The prime-power component of a spectral basis, represented in the interval of residues. -/
def IsComponent (N p b : ℕ) : Prop :=
  b < N ∧ b % (p ^ N.factorization p) = 1 ∧
    ∀ r ∈ N.primeFactors, r ≠ p → r ^ N.factorization r ∣ b

/-- The spectral basis of a positive integer with at least two distinct prime factors. -/
def IsBasis (N : ℕ) (B : Finset ℕ) : Prop :=
  0 < N ∧ 2 ≤ N.primeFactors.card ∧
    ∀ b : ℕ, b ∈ B ↔ ∃ p ∈ N.primeFactors, IsComponent N p b

theorem main : ∀ n : ℕ, 0 < n →
    ∃ N : ℕ → ℕ, ∃ B : Finset ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      N 1 = k * N k ∧ IsBasis (N k) B ∧ ∑ b ∈ B, b = k * N k + 1 := by
  sorry

end OMA.S_oeis_a335084
