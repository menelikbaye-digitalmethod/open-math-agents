import Mathlib

/-!
# A084189: Minimum digit out of both prime factors of the numbers in A046376.

Source: https://oeis.org/A084189
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A084189 (Jason Earls, Jun 20 2003): Conjecture: a(n) is
never greater than 3.

Conventions:
* The sequence has offset 0 (data 2, 2, 3, 1, 1, 1, 1, 1, 0, 1, 0, 1, ...).
* A046376 consists of the palindromes p*q with p, q palindromic primes (p = q allowed); a
  palindrome is a number whose base-10 digit list `Nat.digits 10` equals its reverse. The digits
  of the prime factors are the elements of `Nat.digits 10 p` and `Nat.digits 10 q`.
* `a(n) <= 3` says that some digit of p or of q is at most 3; the statement quantifies over all
  such pairs (p, q), which covers every term of A046376 and its two prime factors.
-/

namespace OMA.S_oeis_a084189

/-- n is a base-10 palindrome. -/
def Pal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- The conjecture recorded in A084189. -/
theorem main : ∀ p q : ℕ, p.Prime → q.Prime → Pal p → Pal q → Pal (p * q) →
    ∃ d ∈ Nat.digits 10 p ++ Nat.digits 10 q, d ≤ 3 := by
  sorry

end OMA.S_oeis_a084189
