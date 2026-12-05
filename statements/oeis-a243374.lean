import Mathlib

/-!
# A243374: Least number k such that n//k and k//n are both prime where // is the concatenation function, or 0 if no such k exists.

Source: https://oeis.org/A243374
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A243374 (Derek Orr, Jun 06 2014): If n ends in a 2, 4,
5, 6, 8, or 0, then a(n) = 0. It is conjectured that the converse is true.

Conventions:
* The sequence has offset 1 (data 1, 0, 1, 0, 0, 0, 1, 0, 7, 0, 3, 0, ...).
* The concatenation n//k of the decimal representations is n * 10^L + k with L the number of
  decimal digits of k (helper `cat`). The converse says: if a(n) = 0 then n ends in 2, 4, 5, 6, 8
  or 0; equivalently, if the last digit of a positive integer n is 1, 3, 7 or 9, then some
  positive k with n//k and k//n both prime exists. This form is stated.
-/

namespace OMA.S_oeis_a243374

/-- The decimal concatenation a//b. -/
def cat (a b : ℕ) : ℕ := a * 10 ^ (Nat.digits 10 b).length + b

/-- The conjecture recorded in A243374. -/
theorem main : ∀ n : ℕ, 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) →
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  sorry

end OMA.S_oeis_a243374
