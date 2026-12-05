import Mathlib

/-!
# Graph of number pairs summing to a square number

Source: https://mathoverflow.net/questions/383891
Credit: @jarrettbranch

The question: *Consider the set ℤ_+ of positive integers and set E = {{a,b} : a ≠ b ∈ ℤ_+ and there
is n ∈ ℤ_+ : a+b = n^2}. Does the graph G = (ℤ_+, E) have cliques of arbitrary sizes?*

Conventions:
* A clique of size `k` is a set of `k` distinct positive integers any two of which sum to a perfect
  square (the sum of two positive integers is positive, so `IsSquare` gives a positive `n`).
* `main` states the affirmative answer: for every `k` there is such a set.
-/

namespace OMA.S_mo_383891

/-- The question of mo-383891, in the affirmative: the square-sum graph on the positive integers has
cliques of every finite size. -/
theorem main : ∀ k : ℕ, ∃ S : Finset ℕ, S.card = k ∧ (∀ x ∈ S, 0 < x) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a + b) := by
  sorry

end OMA.S_mo_383891
