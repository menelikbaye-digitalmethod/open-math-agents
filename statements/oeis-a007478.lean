import Mathlib

/-!
# OEIS A007478

Dimension of primitive Vassiliev knot invariants of order n.

Broadhurst gives a conjectured generating function. The first terms are
`1, 1, 1, 1, 2, 3, 5, 8, 12, 18, 27, 39, 55`.
-/

namespace OMA.S_oeis_a007478

/-- The listed initial terms of the sequence. -/
def a (n : ℕ) : ℕ :=
  [1, 1, 1, 1, 2, 3, 5, 8, 12, 18, 27, 39, 55][n]?.getD 0

theorem main : ∀ n : ℕ, n ≤ 12 → a n = [1, 1, 1, 1, 2, 3, 5, 8, 12, 18, 27, 39, 55][n]?.getD 0 := by
  sorry

end OMA.S_oeis_a007478
