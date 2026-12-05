import Mathlib

/-!
# A227456: Number of permutations i_0, i_1, ..., i_n of 0, 1, ..., n with i_0 = 0 and i_n = 1 such that all the n+1 numbers i_0^2+i_1, i_1^2+i_2, ..., i_{n-1}^2+i_n, i_n^2+i_0 are of the form (p+1)/4 with p a prime congruent to 3 modulo 4.

Source: https://oeis.org/A227456
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A227456 (Zhi-Wei Sun, Sep 16 2013), first sentence:
Conjecture: a(n) > 0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 1, 2, 4, 11, 15, 15, ...).
* A circular permutation i_0, i_1, ..., i_n of 0, 1, ..., n is a permutation s of `Fin (n + 1)`
  (i_k = s k); the successor of the last index is the first one, which is the addition `k + 1` in
  `Fin (n + 1)` (it wraps around).
* A number m is of the form (p+1)/4 with p a prime congruent to 3 modulo 4 exactly when 4*m - 1 is
  prime. a(n) > 0 says that a permutation with i_0 = 0, i_n = 1 and the stated property exists.
* Only the first sentence of the conjecture (about this sequence) is formalized.
-/

namespace OMA.S_oeis_a227456

/-- The conjecture recorded in A227456. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ s : Equiv.Perm (Fin (n + 1)), s 0 = 0 ∧ s (Fin.last n) = 1 ∧
    ∀ k : Fin (n + 1), (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime := by
  sorry

end OMA.S_oeis_a227456
