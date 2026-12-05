import Mathlib

/-!
# Integers n such that n^d + (n+1)^d is never prime

Source: https://mathoverflow.net/questions/371297
Credit: @jarrettbranch

The question: *Let us call an integer n > 0 pure if for all integers d > 0 we have that
n^d + (n+1)^d is not prime. Is the set of pure integers non-empty? Is it computable?*

Conventions:
* `main` addresses the first question and states that a pure integer exists. A disproof shows that
  for every `n > 0` some `n^d + (n+1)^d` is prime. The computability question is not formalized.
-/

namespace OMA.S_mo_371297

/-- `n` is pure: `n^d + (n+1)^d` is composite (not prime) for every `d > 0`. -/
def Pure (n : ℕ) : Prop := ∀ d : ℕ, 0 < d → ¬ (n ^ d + (n + 1) ^ d).Prime

/-- The first question of mo-371297, stated as existence of a pure integer. -/
theorem main : ∃ n : ℕ, 0 < n ∧ Pure n := by
  sorry

end OMA.S_mo_371297
