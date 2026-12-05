import Mathlib

/-!
# A330849: the Isospectral Chain Conjecture

Source: https://oeis.org/A330849
Credit: @dotneet

For `N ≥ 2` with prime factorization `N = ∏ p ^ v_p(N)`, the spectral basis of `N` (Sobczyk 2001)
is the set of CRT prime-power idempotents in `{0, ..., N - 1}`: for each prime `p ∣ N`, with
`q = p ^ v_p(N)` and `m = N / q`, the unique `e ∈ {0, ..., N - 1}` with `e ≡ 1 (mod q)` and
`e ≡ 0 (mod m)` belongs to the spectral basis. For example the spectral basis of `6` is `{3, 4}`
and that of `84` (and of `42`) is `{21, 28, 36}`.

If `N` has at least two distinct prime factors, the spectral sum (the sum of its spectral basis)
has the form `k * N + 1` with `k ≥ 1`; then `index(N) = k`. Two integers are isospectral if they
have the same spectral basis. An isospectral chain of length `n` is a sequence `N₁, ..., Nₙ` of
isospectral integers with `N₁ = 2 * N₂ = ... = n * Nₙ` and `index(Nₖ) = k`. E.g. `84, 42` is a
chain of length 2 and `10980, 5490, 3660` is a chain of length 3.

**Isospectral Chain Conjecture** (OEIS A330849): there exist isospectral chains of any positive
length.

Formalization notes:
* `idempotentsAt N p` is the set of `e < N` with `e % p ^ v_p(N) = 1` and
  `e % (N / p ^ v_p(N)) = 0`; for a prime `p ∣ N` with `N` having at least two prime factors,
  `p ^ v_p(N) ≥ 2` and by CRT this set is the singleton containing the idempotent `e_p`.
* `spectralBasis N` is the union over the prime factors `p` of `N`. Distinct primes give distinct
  idempotents (`e_p ≡ 1` but `e_{p'} ≡ 0` modulo `p ^ v_p(N)`), so the `Finset` sum is the
  spectral sum.
* `N₁ = k * Nₖ` is expressed as `k ∣ N₁` and `Nₖ = N₁ / k`. The condition `k = 1` of the chain
  makes `N₁` itself have index 1.
-/

namespace OMA.S_oeis_a330849

/-- The CRT idempotent(s) of `N` attached to the prime `p`: those `e < N` with
`e ≡ 1 (mod p ^ v_p(N))` and `e ≡ 0 (mod N / p ^ v_p(N))`. -/
def idempotentsAt (N p : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun e =>
    e % p ^ N.factorization p = 1 ∧ e % (N / p ^ N.factorization p) = 0)

/-- The spectral basis of `N`: the set of CRT prime-power idempotents in `{0, ..., N - 1}`. -/
def spectralBasis (N : ℕ) : Finset ℕ :=
  N.primeFactors.biUnion (idempotentsAt N)

/-- The Isospectral Chain Conjecture: for every `n ≥ 1` there is an isospectral chain of length
`n`, i.e. some `N` such that for every `1 ≤ k ≤ n`, `k ∣ N`, `N / k` has at least two prime
factors, `N / k` has the same spectral basis as `N`, and `index(N / k) = k`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
    k ∣ N ∧ 2 ≤ (N / k).primeFactors.card ∧ spectralBasis (N / k) = spectralBasis N ∧
      (spectralBasis (N / k)).sum id = k * (N / k) + 1 := by
  sorry

end OMA.S_oeis_a330849
