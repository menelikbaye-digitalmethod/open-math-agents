import Mathlib

namespace OMA.S_mo_153154

/-- In a complete graph, take disjoint sets S,T of equal size n. The
proposed mixing condition becomes n²/2 ≤ C√(n³), which forces n≤4C².
Thus no fixed C works for complete graphs of unbounded size. This is an
obstruction, not a classification of the mixing property.

Source: https://mathoverflow.net/questions/153154
Formalization: The exact scalar consequence of that equal-size test. -/
theorem main : ∀ n C : ℝ, 0 < n → 0 ≤ C →
    n^2/2 ≤ C*Real.sqrt (n^3) → n ≤ 4*C^2 := by
  sorry

end OMA.S_mo_153154