import Mathlib

/-!
# OEIS A328934: nonsquarefree N with sigma_t(N) mod N purely periodic from t = 1

Source: https://oeis.org/A328934
Credit: Sudharsan Rajendiran

A328934 lists the nonsquarefree `N` with A328919(N) = 1, where A328919(N) is the smallest index
`m` such that from the `m`-th term on the sequence `{sigma_k(N) mod N : k ≥ 0}` enters into a
cycle. The entry shows that `N = 2^k p_1 ... p_(k-1)` (distinct odd primes, `k ≥ 3`) is a term,
and states the conjecture: the smallest `N` such that A328919(N) = 1 and A051903(N) = k is
`N = 2^(k-1) A002110(k-1)` for `k ≥ 3`. We state this conjecture.

Conventions: `sigma_k(N) = Σ_{d | N} d^k` is `ArithmeticFunction.sigma k N`. The sequence
enters into a cycle from index `m` when there is a period `p > 0` with
`sigma_(k+p)(N) ≡ sigma_k(N) (mod N)` for all `k ≥ m`; A328919(N) is the least such `m`.
A051903(N) is the maximal exponent in the prime factorization of `N`. A002110(j) is the product
of the first `j` primes (`Nat.nth Nat.Prime i` for `i < j`).
-/

namespace OMA.S_oeis_a328934

/-- A328919(N): the least `m` such that `k ↦ sigma_k(N) mod N` is periodic from index `m` on. -/
noncomputable def preperiod (N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, m ≤ k →
    ArithmeticFunction.sigma (k + p) N % N = ArithmeticFunction.sigma k N % N}

/-- A051903(N): the maximal exponent in the prime factorization of `N`. -/
def maxExp (N : ℕ) : ℕ := N.primeFactors.sup N.factorization

/-- A002110(j): the product of the first `j` primes. -/
noncomputable def primorialFirst (j : ℕ) : ℕ := ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i

theorem main :
    ∀ k : ℕ, 3 ≤ k →
      IsLeast {N : ℕ | 1 ≤ N ∧ preperiod N = 1 ∧ maxExp N = k}
        (2 ^ (k - 1) * primorialFirst (k - 1)) := by
  sorry

end OMA.S_oeis_a328934
