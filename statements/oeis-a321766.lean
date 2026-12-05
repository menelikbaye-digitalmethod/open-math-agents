import Mathlib

/-!
# A321766: Number of permutations f of {1,...,n} such that 3^k + 3^(f(k)) - 1 is prime for every k = 1,...,n.

Source: https://oeis.org/A321766
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A321766 (Zhi-Wei Sun, Nov 18 2018), conjecture of
Robert Israel: Conjecture: for each n >= 154 there is m <= n such that 3^m + 3^k - 1 is composite
for k = 1..n.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 11, 14, 33, 59, 290, 843, 690, 231, 978, ...).
* m is a positive integer (as k is); 3^m + 3^k - 1 >= 5 for m, k >= 1, so composite is the same as
  not prime.
-/

namespace OMA.S_oeis_a321766

/-- The conjecture recorded in A321766. -/
theorem main : ∀ n : ℕ, 154 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ¬ (3 ^ m + 3 ^ k - 1).Prime := by
  sorry

end OMA.S_oeis_a321766
