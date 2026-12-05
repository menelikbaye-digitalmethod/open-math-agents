import Mathlib

/-!
# A228956: Number of undirected circular permutations i_0, i_1, ..., i_n of 0, 1, ..., n such that all the 2*n+2 numbers |i_0 +/ - i_1|, |i_1 +/ - i_2|, ..., |i_{n-1} +/ - i_n|, |i_n +/ - i_0| have the form (p-1)/2 with p an odd prime.

Source: https://oeis.org/A228956
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228956 (Zhi-Wei Sun, Sep 09 2013): Conjecture: a(n) >
0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 5, 9, 17, 84, 30, 127, 791, 2404, ...).
* A circular permutation i_0, i_1, ..., i_n of 0, 1, ..., n is a permutation s of `Fin (n + 1)`
  (i_k = s k); the successor of the last index is the first one, which is the addition `k + 1` in
  `Fin (n + 1)` (it wraps around).
* A number m has the form (p-1)/2 with p an odd prime exactly when 2*m + 1 is prime. |i - j| is
  `Int.natAbs` of the integer difference. a(n) > 0 says that a circular permutation with the
  stated property exists.
-/

namespace OMA.S_oeis_a228956

/-- The conjecture recorded in A228956. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ s : Equiv.Perm (Fin (n + 1)), ∀ k : Fin (n + 1),
    (2 * Int.natAbs (((s k).val : ℤ) - ((s (k + 1)).val : ℤ)) + 1).Prime ∧
    (2 * ((s k).val + (s (k + 1)).val) + 1).Prime := by
  sorry

end OMA.S_oeis_a228956
