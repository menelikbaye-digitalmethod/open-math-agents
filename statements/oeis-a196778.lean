import Mathlib

/-!
# OEIS A196778: primes of the form 4^n ± 4^k ± 1

Source: https://oeis.org/A196778 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the number of primes in the form of 4^n ± 4^k ± 1, while
0 <= k < n (offset 1; a(1) = 1 since 2 = 4^1 - 4^0 - 1).

Conjecture (in the entry): all elements of this sequence are greater than 0.

Formalization notes:
* a(n) > 0 for n ≥ 1 means that for some 0 ≤ k < n and some choice of the two
  signs, 4^n ± 4^k ± 1 is prime. The expression is computed in ℤ and is
  required to equal a prime natural number (it is positive anyway for n ≥ 1).
-/

namespace OMA.S_oeis_a196778

/-- For every n ≥ 1 some number 4^n ± 4^k ± 1 with 0 ≤ k < n is prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ, k < n ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) = 4 ^ n + s * 4 ^ k + t := by
  sorry

end OMA.S_oeis_a196778
