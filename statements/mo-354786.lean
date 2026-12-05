import Mathlib

/-!
The question asks whether Furstenberg's topological proof that there are infinitely many primes is
a one-off or part of a method that applies elsewhere. This file states the theorem that proof
establishes: the set of prime numbers is infinite.

Source: https://mathoverflow.net/questions/354786
-/

namespace OMA.S_mo_354786

/-- The set of primes is infinite. -/
theorem main : {p : ℕ | p.Prime}.Infinite := by
  sorry

end OMA.S_mo_354786
