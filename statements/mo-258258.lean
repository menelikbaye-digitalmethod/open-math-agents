import Mathlib

/-!
# Number of 0/1 matrices with pairwise distinct rows and pairwise distinct columns
The question asks how many matrices M in {0,1}^{r x c} have all rows distinct and all
columns distinct. This file formalizes only the first counting question, for the explicit
small sizes (r, c) = (1,1), (2,2), (2,3), (3,3), (3,4): the number of such matrices is
2, 10, 24, 264 and 1608 respectively.

Source: https://mathoverflow.net/questions/258258

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_258258

/-- The number of `r x c` 0/1 matrices whose rows are pairwise distinct and whose columns
are pairwise distinct. -/
def count (r c : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Fin r → Fin c → Bool =>
    Function.Injective M ∧ Function.Injective (fun j i => M i j))).card

theorem main : count 1 1 = 2 ∧ count 2 2 = 10 ∧ count 2 3 = 24 ∧ count 3 3 = 264 ∧
    count 3 4 = 1608 := by sorry

end OMA.S_mo_258258
