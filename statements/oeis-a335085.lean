import Mathlib

/-!
# The Isospectral Chain Conjecture

Source: https://oeis.org/A335085
Credit: @harryxo

The Isospectral Chain Conjecture says that there exist isospectral chains of any positive
length. A chain of length n consists of N₁, …, Nₙ with the same spectral basis,
N₁ = k Nₖ for every k from 1 to n, and spectral index k for Nₖ.

Formalization notes:
* A spectral basis for N contains one least nonnegative Chinese remainder representative for
  each maximal prime power in N. The representative is 1 modulo its own prime power and 0
  modulo every other prime power. The distinct primes and their positive exponents are
  specified by a prime factorization of N.
* The spectral index condition at Nₖ is that the sum of the common basis equals k Nₖ + 1.
  The basis is a finite set of natural numbers. Its factorization must have at least two primes,
  as in the definition of spectral index in the entry.
* The witnesses for the kth integer range over exactly 1 ≤ k ≤ n. The conjecture asks for
  chains of each positive length. The sequence name concerns maximal chains of length six.
-/

namespace OMA.S_oeis_a335085

/-- The least nonnegative Chinese remainder representatives for the prime-power factors of N. -/
def IsSpectralBasis (N : ℕ) (B : Finset ℕ) : Prop :=
  ∃ (S : Finset ℕ) (e b : ℕ → ℕ),
    2 ≤ S.card ∧
    (∀ p ∈ S, p.Prime ∧ 0 < e p) ∧
    N = ∏ p ∈ S, p ^ e p ∧
    B = S.image b ∧
    ∀ p ∈ S, b p < N ∧ b p ≡ 1 [MOD p ^ e p] ∧
      ∀ q ∈ S, q ≠ p → q ^ e q ∣ b p

theorem main : ∀ n : ℕ, 0 < n →
    ∃ (N : ℕ) (B : Finset ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ M : ℕ, N = k * M ∧ IsSpectralBasis M B ∧ ∑ b ∈ B, b = k * M + 1 := by
  sorry

end OMA.S_oeis_a335085
