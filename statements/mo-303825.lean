import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

/-!
# Problem with the vertices of a convex quadrilateral on integer lattice

Source: https://mathoverflow.net/questions/303825 (B. Gimazid, 28 June 2018).
Credit: @yhay81

Let `x₁, x₂, x₃, x₄` be four integer points of the plane with nonnegative coordinates that
form a convex quadrilateral, and let `x = x₁ + x₂ + x₃ + x₄`. The question asks whether `x`
can always be written as a nonnegative integer combination of at most three integer points
lying inside or on the edges of the quadrilateral. This first (planar) question is stated
here; the answer in the comments is yes.

The closed quadrilateral is the convex hull of its four vertices in `ℝ²`. "At most three
points" is stated as exactly three points `p, q, r` of the quadrilateral with coefficients
`a, b, c : ℕ`, which may vanish and the points may repeat. "Forming a convex quadrilateral" is
stated as: for some labelling of the four points as `A, B, C, D` (in cyclic order) the two
diagonals, the closed segments `AC` and `BD`, meet. The diagonals of every convex quadrilateral
meet, so every configuration of the question satisfies this hypothesis (it also admits some
degenerate configurations, which only makes the statement stronger).

Not stated here: the later edit asking about `2n` points in dimension `n ≥ 3`, which has no
settled answer on the source page.
-/

namespace OMA.S_mo_303825

/-- An integer point of the plane, viewed in `ℝ²`. -/
def toPlane (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- The closed quadrilateral (convex hull) spanned by the four points. -/
def quad (x : Fin 4 → ℤ × ℤ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range fun i => toPlane (x i))

/-- The four points are the vertices of a convex quadrilateral: for some cyclic labelling
`A = x (σ 0), B = x (σ 1), C = x (σ 2), D = x (σ 3)` the diagonals `AC` and `BD` meet. -/
def ConvexQuadrilateral (x : Fin 4 → ℤ × ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4),
    (segment ℝ (toPlane (x (σ 0))) (toPlane (x (σ 2))) ∩
      segment ℝ (toPlane (x (σ 1))) (toPlane (x (σ 3)))).Nonempty

theorem main :
    ∀ x : Fin 4 → ℤ × ℤ, (∀ i, 0 ≤ (x i).1 ∧ 0 ≤ (x i).2) → ConvexQuadrilateral x →
      ∃ p q r : ℤ × ℤ, toPlane p ∈ quad x ∧ toPlane q ∈ quad x ∧ toPlane r ∈ quad x ∧
        ∃ a b c : ℕ, ∑ i, x i = a • p + b • q + c • r := by
  sorry

end OMA.S_mo_303825
