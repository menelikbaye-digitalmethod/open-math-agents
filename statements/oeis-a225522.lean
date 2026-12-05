import Mathlib

/-!
# A225522: Levy's conjecture and generalization. Irregular triangle read by rows: row n gives all odd  numbers T(n,k) > 2^(n+1) + 1 such that T(n,k) = p + q*2^n is impossible, where p and q are prime numbers and k = 1..r.

Source: https://oeis.org/A225522
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A225522 (Michel Lagneau, May 09 2013), third comment
(generalization): Conjecture: for each integer n > 1, all odd numbers > 2^(n+1) + 1 are of the
form p + q*2^n, except for a finite set of integers {n_1, n_2,..., n_r}, where p and q are prime
numbers.

Conventions:
* The sequence has offset 1 (data 0, 77, 25, 49, 41, 47, 57, 81, 113, 167, 203, 233, ...).
* For each n > 1 the exceptional odd numbers m > 2^(n+1) + 1 that are not p + q*2^n with p, q
  prime form a finite set (`Set.Finite`); this is the stated generalization (Levy's conjecture
  itself is the case n = 1 with an empty exceptional set, quoted but not formalized here).
-/

namespace OMA.S_oeis_a225522

/-- The conjecture recorded in A225522. -/
theorem main : ∀ n : ℕ, 1 < n → Set.Finite {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n} := by
  sorry

end OMA.S_oeis_a225522
