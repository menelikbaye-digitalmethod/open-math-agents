import Mathlib

/-!
# OEIS A086212: primes in A071998

Source: https://oeis.org/A086212

Credit: @max-otc

Conjecture: there are infinitely many primes in A071998.
A071998(n): write n in binary, read that digit string as a decimal number m, then write m in binary and read the result as a decimal number (A071998 lists these binary strings, offset 0).
Here a n is that final digit string read as a natural number in base 10. The claim is that infinitely many primes occur as values of a.
-/

namespace OMA.S_oeis_a086212

/-- A071998 (offset 0): binary digits of n read in base 10, then binary digits of that
number read again in base 10. -/
def a (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 2 (Nat.ofDigits 10 (Nat.digits 2 n)))

theorem main : {p : ℕ | p.Prime ∧ ∃ n, a n = p}.Infinite := by
  sorry

end OMA.S_oeis_a086212
