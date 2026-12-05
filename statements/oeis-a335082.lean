import Mathlib

/-!
# A335082: Isospectral Chain Conjecture

Source: https://oeis.org/A335082
Credit: @harryxo

The entry conjectures that there exist isospectral chains of any positive length.

Formalization notes:
* The spectral basis of an integer `N > 1` consists of the least nonnegative representatives
  of the primitive idempotents of `ℤ/Nℤ`. For a prime `p` dividing `N`, the corresponding
  representative is 1 modulo the full power of `p` in `N` and 0 modulo every other such
  prime power. This is the Chinese remainder description of the spectral basis in the
  Sobczyk reference linked by the entry.
* The first term is `N`, and the term at index `k` is `N / k`. The condition `k ∣ N` makes this
  division exact. All terms have the same basis as `N`.
* The index of the term at position `k` is `k` when its spectral sum is `k * (N / k) + 1`.
  The spectrum is a finite set of representatives, so the spectral sum is its `Finset` sum.
-/

namespace OMA.S_oeis_a335082

/-- Canonical representatives of the primitive idempotents modulo `N`. -/
def basis (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun e =>
    ∃ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      e ≡ (if q = p then 1 else 0) [MOD q ^ N.factorization q]

/-- Isospectral chains exist for every positive length. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ N : ℕ, 0 < N ∧ ∀ k ∈ Finset.Icc 1 n,
    k ∣ N ∧ 2 ≤ (N / k).primeFactors.card ∧ basis (N / k) = basis N ∧
      (∑ e ∈ basis (N / k), e) = k * (N / k) + 1 := by
  sorry

end OMA.S_oeis_a335082
