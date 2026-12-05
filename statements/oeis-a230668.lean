import Mathlib

/-!
# A230668: Smallest of 5 consecutive odd numbers that are primes or pseudoprime (base 2).

Source: https://oeis.org/A230668
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A230668 (Shyam Sunder Gupta, Oct 27 2013): It is
conjectured that all numbers in this sequence ends in 1.

Conventions:
* The sequence has offset 1 (data 280743771536011781, 666787209284980781, 1386744766793550161,
  6558237049521329741, 11646802313400102461, ...).
* An odd number m is a prime or a base-2 (Fermat) pseudoprime exactly when m is prime or m > 1 and
  2^(m-1) == 1 (mod m); this is the predicate `Good`. The terms are the odd m such that m, m+2,
  m+4, m+6, m+8 are all Good; ending in the digit 1 is m % 10 = 1.
-/

namespace OMA.S_oeis_a230668

/-- m is a prime or a base-2 Fermat pseudoprime. -/
def Good (m : ℕ) : Prop := m.Prime ∨ (1 < m ∧ 2 ^ (m - 1) % m = 1)

/-- The conjecture recorded in A230668. -/
theorem main : ∀ m : ℕ, Odd m → (∀ i : ℕ, i < 5 → Good (m + 2 * i)) → m % 10 = 1 := by
  sorry

end OMA.S_oeis_a230668
