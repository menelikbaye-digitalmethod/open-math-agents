import Mathlib

/-!
# A dance of cost 42 on eight dancers in which all pairs meet

Question: apply the permutation (1,3,0,5,2,7,4,6) to the integers 0..7 three times. The question
states that in this "dance" every unordered pair of {0..7} occupies adjacent positions at some
point, that the permutation displaces the elements by a total distance (cost) of 14, so the dance
costs 3 x 14 = 42. The asker is reasonably confident, without proof, that 42 is minimal for n = 8
and asks about restricted versions of such dances.

Formalized here: the explicit permutation p = (1,3,0,5,2,7,4,6) of Fin 8 is a bijection; its cost
(sum of |p i - i|) is 14; and for the arrangements p^[k] (k = 0, 1, 2, 3; position i holds the
element p^[k] i, k = 0 being the starting arrangement 0..7) every unordered pair of distinct
dancers is adjacent in at least one of the four arrangements. The minimality of cost 42 and the
actual question about restricted dances are not formalized.

Source: https://mathoverflow.net/questions/61905
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_61905

theorem main : ∀ p : Fin 8 → Fin 8, p = ![1, 3, 0, 5, 2, 7, 4, 6] →
    Function.Bijective p ∧
    (∑ i : Fin 8, |((p i : ℕ) : ℤ) - ((i : ℕ) : ℤ)|) = 14 ∧
    (∀ a b : Fin 8, a ≠ b → ∃ k : ℕ, k ≤ 3 ∧ ∃ i j : Fin 8, (j : ℕ) = (i : ℕ) + 1 ∧
      ((p^[k] i = a ∧ p^[k] j = b) ∨ (p^[k] i = b ∧ p^[k] j = a))) := by sorry

end OMA.S_mo_61905
