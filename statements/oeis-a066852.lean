import Mathlib

/-!
# A066852: Odd values arising in A066820.

Source: https://oeis.org/A066852
Credit: @jsnider3

Formalizes the conjecture recorded in A066852:
Conjecture: There are an infinite number of odd values in A066820.

Conventions:
* A066820 consists of the integers of the form phi(n^2+1)/n: the quotients phi(n^2+1)/n for the
  n >= 1 such that n divides phi(n^2+1). A value v arises when n * v = phi(n^2+1) for some n >= 1.
  The odd values for n < 12000 are 1, 25, 1105, 5095, 8925, the first listed terms of A066852.
* An infinite number of odd values is read as an infinite set of distinct odd values. (Each value
  arises for only finitely many n, since phi(n^2+1)/n tends to infinity, so this is the same as
  infinitely many n giving an odd value.)
-/

namespace OMA.S_oeis_a066852

/-- The conjecture recorded in A066852. -/
theorem main : {v : ℕ | Odd v ∧ ∃ n : ℕ, 0 < n ∧ n * v = Nat.totient (n ^ 2 + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a066852
