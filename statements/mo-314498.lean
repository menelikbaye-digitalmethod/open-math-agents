import Mathlib

namespace OMA.S_mo_314498

/--
# The geometry and arithmetic of the intersection of a cubic and quadric threefold
Source: https://mathoverflow.net/questions/314498

A counterexample to unconditional Zariski density: take the integer homogeneous
forms `∑ xᵢ²` and `∑ xᵢ³` in five variables. Their rational common cone is just
the origin, so the projective intersection has no rational points. The displayed
nonzero complex common zero shows the projective intersection is nonempty.
Thus its empty set of rational points cannot be Zariski dense.
-/
theorem main :
    (∀ x : Fin 5 → ℚ,
      (∑ i, x i ^ 2 = 0 ∧ ∑ i, x i ^ 3 = 0) → x = 0) ∧
    (let z : Fin 5 → ℂ := ![1, Complex.I, -1, -Complex.I, 0]
     ∑ i, z i ^ 2 = 0 ∧ ∑ i, z i ^ 3 = 0 ∧ z 0 ≠ 0) := by sorry

end OMA.S_mo_314498
