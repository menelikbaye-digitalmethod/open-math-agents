import Mathlib

/-!
# A335083: First elements of maximal isospectral chains of length 4.

Source: https://oeis.org/A335083
Credit: Walter Kehowski

Isospectral Chain Conjecture (stated on OEIS A335083):
There exist isospectral chains of any positive length.

Conventions:
- For a positive integer `N` with prime factorization `N = ∏ p_i^{a_i}`, the spectral basis of `N`
  consists of the canonical representatives `e ∈ {0, ..., N - 1}` of the primitive orthogonal
  idempotents of `ℤ / Nℤ`, namely the unique `e < N` with `e ≡ 1 (mod p_i^{a_i})` and
  `(N / p_i^{a_i}) ∣ e` for each prime factor `p_i` of `N`.
- The spectral sum of `N` is the sum of the elements of its spectral basis. When `N` has at least
  two distinct prime factors, its spectral sum is of the form `k * N + 1` for a positive integer `k`,
  called the index of `N`.
- Two integers are isospectral if they have the same spectral basis. An isospectral chain of length
  `n` is a sequence `N 1, ..., N n` of integers with at least two distinct prime factors sharing the
  same spectral basis such that `N 1 = k * N k` and `index(N k) = k` for all `1 ≤ k ≤ n`.
-/

namespace OMA.S_oeis_a335083

/-- The spectral basis of `N`: the canonical representatives `e < N` of the primitive orthogonal
idempotents of `ℤ / Nℤ`. -/
def spectralBasis (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun e =>
    ∃ p ∈ N.primeFactors,
      let q := p ^ N.factorization p
      e % q = 1 ∧ (N / q) ∣ e

/-- The spectral sum of `N`: the sum of the elements of its spectral basis. -/
def spectralSum (N : ℕ) : ℕ :=
  ∑ e ∈ spectralBasis N, e

/-- `N` has at least two distinct prime factors and spectral index `k`, meaning its spectral sum
equals `k * N + 1` with `k ≥ 1`. -/
def HasSpectralIndex (N k : ℕ) : Prop :=
  2 ≤ N.primeFactors.card ∧ 1 ≤ k ∧ spectralSum N = k * N + 1

/-- `N 1, ..., N n` forms an isospectral chain of length `n`: all terms share the same spectral
basis, `N 1 = k * N k`, and `index(N k) = k` for every `1 ≤ k ≤ n`. -/
def IsIsospectralChain (n : ℕ) (N : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    N 1 = k * N k ∧
    spectralBasis (N k) = spectralBasis (N 1) ∧
    HasSpectralIndex (N k) k

/-- Isospectral Chain Conjecture: There exist isospectral chains of any positive length. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ → ℕ, IsIsospectralChain n N := by
  sorry

end OMA.S_oeis_a335083
