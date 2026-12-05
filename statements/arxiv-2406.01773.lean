import Mathlib

namespace OMA.S_arxiv_2406_01773

open scoped BigOperators
open Set

abbrev Point := Fin 3 → ℝ

/-- The hyperplane through `z` perpendicular to `z - y` supports
the polytope. The side of the inequality follows from `y` being interior. -/
def IsNormalBase (P : Set Point) (y z : Point) : Prop :=
  z ∈ P ∧ z ≠ y ∧
    ∀ x ∈ P, (∑ i : Fin 3, (z i - y i) * (x i - z i)) ≤ 0

/-- The ten-normals conjecture as stated for convex polytopes in the
introduction. The interior condition restricts to dimension three.
Source: https://arxiv.org/html/2406.01773 -/
theorem main :
    ∀ (n : ℕ) (points : Fin n → Point),
      let P := convexHull ℝ (range points)
      (interior P).Nonempty →
      ∃ y ∈ interior P, ∃ bases : Fin 10 ↪ Point,
        ∀ i, IsNormalBase P y (bases i) := by
  sorry

end OMA.S_arxiv_2406_01773
