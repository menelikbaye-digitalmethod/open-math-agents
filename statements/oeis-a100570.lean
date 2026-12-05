import Mathlib

/-!
# A100570: Numbers that are not the sum of a square and a semiprime.

Source: https://oeis.org/A100570
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A100570 (Jonathan Vos Post, Nov 29 2004), Vladimir
Shevelev, May 01 2014: The statement about the finiteness of this sequence (namely, a(n)<=657)

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 12, 17, 28, 32, 72, 108, 117, 297, 657, ...).
* A semiprime is a product p*q of two primes (not necessarily distinct); a square is k^2 with k a
  natural number (0 included). The terms are positive integers (offset 1, first term 1).
* The finiteness statement meant in the entry (there are no further terms after a(12) = 657) is
  rendered as: the set of all terms is exactly the set of the 12 known terms.
-/

namespace OMA.S_oeis_a100570

/-- The conjecture recorded in A100570. -/
theorem main : {m : ℕ | 0 < m ∧ ¬ ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m = k ^ 2 + p * q} =
    ({1, 2, 3, 12, 17, 28, 32, 72, 108, 117, 297, 657} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a100570
