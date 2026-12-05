import Mathlib

/-!
# MO 161311: k-tuples of permutations whose columns are permutations (Latin squares), k = 1, 2, 3

Source: https://mathoverflow.net/questions/161311
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for the number of k-tuples (sigma_1, ..., sigma_k) of permutations of
{1..k} such that for each j the map i -> sigma_i(j) is also a permutation (equivalently the k x k
matrices M_{i,j} = sigma_i(j) with every row and every column a permutation, i.e. Latin squares).
This file formalizes the counts in the special cases k = 1, 2, 3 only (a finite computation, not
the general formula): the numbers are 1, 2 and 12.
-/

namespace OMA.S_mo_161311

/-- The number of k-tuples of permutations of Fin k all of whose column maps are bijections. -/
def count (k : ℕ) : ℕ :=
  Fintype.card {σ : Fin k → Equiv.Perm (Fin k) // ∀ j : Fin k, Function.Bijective (fun i => σ i j)}

theorem main : count 1 = 1 ∧ count 2 = 2 ∧ count 3 = 12 := by sorry

end OMA.S_mo_161311
