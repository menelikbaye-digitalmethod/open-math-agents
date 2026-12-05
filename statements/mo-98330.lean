import Mathlib

/-!
# Two disjoint sets that agree modulo small k
For finite sets A, B of positive integers, A mod k is the multiset obtained by reducing
every element modulo k. The question asks for the least k with A mod k != B mod k and
gives an example: A = {2, 4, 11, 15}, B = {6, 8, 13, 17}, for which A mod i = B mod i for
i = 2, 3 but A mod 4 != B mod 4. This file formalizes exactly that example: the sets are
disjoint with four elements each, the reductions agree for k = 1, 2, 3, and they differ
for k = 4, so the least such k is 4. The general formula in n and m is not formalized.

Source: https://mathoverflow.net/questions/98330
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_98330

/-- The multiset `A mod k`. -/
def modMS (A : Finset ℕ) (k : ℕ) : Multiset ℕ := A.val.map (fun a => a % k)

theorem main : ∃ A B : Finset ℕ, A = {2, 4, 11, 15} ∧ B = {6, 8, 13, 17} ∧
    Disjoint A B ∧ A.card = 4 ∧ B.card = 4 ∧
    (∀ k : ℕ, 1 ≤ k → k < 4 → modMS A k = modMS B k) ∧ modMS A 4 ≠ modMS B 4 := by sorry

end OMA.S_mo_98330
