import Mathlib

/-!
# OEIS A214625: iterating `n ↦ n + (number of Fermi-Dirac factors of n) - 1`

Source: https://oeis.org/A214625
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Every `n ≥ 2` has a unique factorization `n = r_1 r_2 ⋯ r_k` into distinct numbers from A050376
(the numbers `p^(2^j)`, `p` prime, `j ≥ 0`): its Fermi-Dirac factorization. Set
`g(n) = n + k - 1` and let `g_i` be its `i`-th iterate (`g_0(n) = n`). Then `a(n)` is the minimal
`i` such that `g_i(n)` is in A050376 (offset 2: `0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 1, …`;
e.g. `24 = 2·3·4` gives `24 → 26 → 27 → 28 → 29`, so `a(24) = 4`). The entry states the
conjecture: `a(n)` exists for every `n ≥ 2`.

Conventions:
* Writing `n = ∏ p^(e_p)` and each exponent `e_p` in binary, the Fermi-Dirac factors of `n` are the
  `p^(2^j)` for the binary digits `1` of `e_p`, so their number `k` is the sum over the primes
  `p ∣ n` of the number of ones in the binary expansion of `e_p`. This is `fdCount`.
* For `n ≥ 2`, `n` is in A050376 exactly when it has a single Fermi-Dirac factor, i.e.
  `fdCount n = 1`. Since `fdCount n ≥ 1` for `n ≥ 2`, `g` never decreases, so every iterate is
  again `≥ 2`.
-/

namespace OMA.S_oeis_a214625

/-- The number of Fermi-Dirac factors of `n`: the total number of binary ones in the exponents of
its prime factorization. -/
def fdCount (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (Nat.digits 2 (n.factorization p)).sum

/-- `g(n) = n + k - 1`, where `k` is the number of Fermi-Dirac factors of `n`. -/
def g (n : ℕ) : ℕ :=
  n + fdCount n - 1

/-- The conjecture stated in the entry: for every `n ≥ 2`, some iterate `g_i(n)` lies in
A050376, i.e. has exactly one Fermi-Dirac factor. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, fdCount (g^[i] n) = 1 := by
  sorry

end OMA.S_oeis_a214625
