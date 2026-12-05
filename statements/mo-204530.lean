import Mathlib

/-!
# Primality and squarefreeness of the partition function

Source: https://mathoverflow.net/questions/204530
Credit: @jarrettbranch

The question: *I assume it is open that there are infinitely many n for which p(n) is prime. Is
this true? ... A similar question on the square-freeness of p(n).*

Conventions:
* The partition function `p(n)` is `Fintype.card (Nat.Partition n)`.
* `main` states the affirmative answers to both questions: `p(n)` is prime for infinitely many `n`,
  and squarefree for infinitely many `n`. (The density question is not stated.)
-/

namespace OMA.S_mo_204530

/-- The partition function `p(n)`. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The questions of mo-204530, in the affirmative: `p(n)` is prime for infinitely many `n`, and
squarefree for infinitely many `n`. -/
theorem main : {n : ℕ | (p n).Prime}.Infinite ∧ {n : ℕ | Squarefree (p n)}.Infinite := by
  sorry

end OMA.S_mo_204530
