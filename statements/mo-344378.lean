import Mathlib

/-!
The question asks about Hilbert's solution of Waring's problem, that for each k every natural
number is a sum of a bounded number g(k) of k-th powers. This file states the case k = 2 settled by
Lagrange: every natural number is a sum of four squares, so g(2) ≤ 4.

Source: https://mathoverflow.net/questions/344378
-/

namespace OMA.S_mo_344378

/-- Waring's problem for squares (Lagrange): every n is a sum of four squares. -/
theorem main : ∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  sorry

end OMA.S_mo_344378
