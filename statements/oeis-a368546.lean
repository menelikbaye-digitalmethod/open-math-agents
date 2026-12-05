import Mathlib

/-!
# A368546: the Markov tree and the uniqueness conjecture

Source: https://oeis.org/A368546
Credit: @jarrettbranch

A368546 is an alternative version of the Markov tree (A327345) of Markov triples, the positive
integer solutions of `x^2 + y^2 + z^2 = 3xyz`. The entry records: *An open problem is to prove the
uniqueness conjecture, which asserts that the largest element of a triple determines the other
two.*

Conventions:
* Triples are taken in sorted order `a ≤ b ≤ c` (the largest element is `c`). `main` states that
  two sorted Markov triples with the same largest element are equal.
-/

namespace OMA.S_oeis_a368546

/-- `(a, b, c)` is a Markov triple of positive integers: `a^2 + b^2 + c^2 = 3abc`. -/
def IsMarkov (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

/-- The Markov uniqueness conjecture (OEIS A368546): the largest element of a Markov triple
determines the other two. -/
theorem main : ∀ a b c a' b' : ℕ, a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → a = a' ∧ b = b' := by
  sorry

end OMA.S_oeis_a368546
