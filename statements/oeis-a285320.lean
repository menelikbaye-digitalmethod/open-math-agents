import Mathlib

/-!
# A285320: all terms are well-defined (finite)

Source: https://oeis.org/A285320
Credit: @max-otc

Conjecture: for every n ≥ 0, iterating A048675 starting from n eventually reaches 0 or a non-squarefree number. That is exactly the claim that the recursion defining a(n) terminates, so every a(n) is finite.
Conventions: A048675(n) = Sum over p^e exactly dividing n of e * 2^(pi(p)-1), with A048675(0) = 0 (empty factorization). The offset is 0 and n ranges over all of ℕ.
Not stated here: the consequence for the conjecture in A019565.
-/

namespace OMA.S_oeis_a285320

/-- A048675: sum of e * 2^(pi(p)-1) over the prime powers p^e exactly dividing n; it is 0 at n = 0. -/
def f (n : ℕ) : ℕ :=
  n.factorization.sum fun p e => e * 2 ^ (Nat.primeCounting p - 1)

/-- Every starting value n reaches 0 or a non-squarefree number after finitely many iterations of f. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, f^[k] n = 0 ∨ ¬ Squarefree (f^[k] n) := by
  sorry

end OMA.S_oeis_a285320
