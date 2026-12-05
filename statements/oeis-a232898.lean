import Mathlib

/-!
# A232898: Least positive integer m such that {C(2k,k) + k: k = 1,...,m} contains a complete system of residues modulo n, or 0 if such a number m does not exist.

Source: https://oeis.org/A232898
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A232898 (Zhi-Wei Sun, Dec 02 2013), part (i), first
sentence: (i) Let n be any positive integer. Then 0 < a(n) <= n^2/2 + 3.

Conventions:
* The sequence has offset 1 (data 1, 2, 7, 5, 10, 12, 9, 24, 31, 22, 59, 25, ...).
* C(2k,k) is `Nat.centralBinom k`. a(n) is the least positive m such that {C(2k,k) + k: k =
  1,...,m} contains a complete system of residues modulo n, so 0 < a(n) <= n^2/2 + 3 says that
  such an m with 2*m <= n^2 + 6 exists (if the set for m contains a complete system then so does
  the set for any larger m).
* Only the first sentence of part (i) is formalized.
-/

namespace OMA.S_oeis_a232898

/-- The conjecture recorded in A232898. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ 2 * m ≤ n ^ 2 + 6 ∧
    ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k + k) % n = r := by
  sorry

end OMA.S_oeis_a232898
