import Mathlib

/-!
# A228917: Number of undirected circular permutations i_0, i_1, ..., i_n of 0, 1, ..., n such that i_0+i_1, i_1+i_2, ...,i_{n-1}+i_n, i_n+i_0 are among those k with 6*k-1 and 6*k+1 twin primes.

Source: https://oeis.org/A228917
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228917 (Zhi-Wei Sun, Sep 08 2013): Conjecture: a(n) >
0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 2, 2, 5, 2, 12, 39, 98, 526, ...).
* A circular permutation i_0, i_1, ..., i_n of 0, 1, ..., n is a permutation s of `Fin (n + 1)`
  (i_k = s k); the successor of the last index is the first one, which is the addition `k + 1` in
  `Fin (n + 1)` (it wraps around).
* a(n) > 0 says that a circular permutation exists all of whose adjacent sums k satisfy: 6*k - 1
  and 6*k + 1 are twin primes (both prime).
-/

namespace OMA.S_oeis_a228917

/-- The conjecture recorded in A228917. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ s : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
    (6 * ((s k).val + (s (k + 1)).val) - 1).Prime ∧ (6 * ((s k).val + (s (k + 1)).val) + 1).Prime := by
  sorry

end OMA.S_oeis_a228917
