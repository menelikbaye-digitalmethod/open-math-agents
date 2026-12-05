import Mathlib

/-!
# A339624: Perfect powers p^k, k >= 2 of palindromic primes p when p^k is not a palindrome.

Source: https://oeis.org/A339624
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A339624 (Bernard Schott, Dec 10 2020), Simmons
conjecture quoted in the second comment: G. J. Simmons conjectured there are no palindromes of
form n^k for k >= 5 (and n > 1) (see Simmons p. 98).

Conventions:
* The sequence has offset 1 (data 16, 25, 27, 32, 49, 64, 81, 125, 128, 243, 256, 512, ...).
* A palindrome is a number whose base-10 digit list `Nat.digits 10 m` equals its reverse
  (predicate `Pal`). The conjecture says that n^k is not a palindrome for n > 1 and k >= 5.
-/

namespace OMA.S_oeis_a339624

/-- m is a base-10 palindrome. -/
def Pal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- The conjecture recorded in A339624. -/
theorem main : ∀ n k : ℕ, 1 < n → 5 ≤ k → ¬ Pal (n ^ k) := by
  sorry

end OMA.S_oeis_a339624
