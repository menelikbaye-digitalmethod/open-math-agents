import Mathlib

/-!
The question asks how two Catalan families attached to a polynomial (noncrossing matchings and
triangulations) are related, since both are counted by Catalan numbers. This file states the count
for a standard Catalan family: there are exactly catalan n binary trees with n internal nodes.

Source: https://mathoverflow.net/questions/87548
-/

namespace OMA.S_mo_87548

/-- The binary trees with n internal nodes are counted by catalan n. -/
theorem main : ∀ n : ℕ, (BinaryTree.treesOfNumNodesEq n).card = catalan n := by
  sorry

end OMA.S_mo_87548
