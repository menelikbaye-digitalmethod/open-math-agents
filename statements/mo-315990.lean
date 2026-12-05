import Mathlib

/-!
The question asks for proofs that there are infinitely many primes that use ideas from algebraic
geometry. This file states the theorem such proofs establish: above every natural number n there
is a prime p > n.

Source: https://mathoverflow.net/questions/315990
-/

namespace OMA.S_mo_315990

/-- For every n there is a prime p with n < p. -/
theorem main : ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ n < p := by
  sorry

end OMA.S_mo_315990
