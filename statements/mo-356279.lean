import Mathlib

/-!
# On fair bisectors of planar convex regions

Source: https://mathoverflow.net/questions/356279

Question 2 asks whether a convex region can admit cuts for arbitrarily many
different fractions, where the cut removes the same fraction of the area and
of the original outer boundary length.

Formalization notes:
* A triangular convex region is specified by its three vertices in the real
  plane. Positive area ensures that the region is nondegenerate. The area
  is half the absolute determinant of the two side vectors.
* A line through the points at fractions `u` and `v` along the two sides
  from the first vertex cuts off a triangle. Each side parameter is strictly
  between zero and one.
* The length of the original outer boundary in the cut-off piece is the sum
  of the lengths of the two side portions. Euclidean lengths are computed
  from the coordinates. The new edge is internal to the original region.
* A single triangular witness is used for all numbers of distinct fractions.
  An injective family indexed by `Fin n` expresses at least `n` distinct
  realizable fractions.
-/

namespace OMA.S_mo_356279

noncomputable def area (A B C : ℝ × ℝ) : ℝ :=
  |(B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)| / 2

noncomputable def sideLength (A B : ℝ × ℝ) : ℝ :=
  Real.sqrt ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)

def HasCut (A B C : ℝ × ℝ) (t : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
    let P := A + u • (B - A)
    let Q := A + v • (C - A)
    area A P Q = t * area A B C ∧
      sideLength A P + sideLength A Q =
        t * (sideLength A B + sideLength B C + sideLength C A)

theorem main : ∃ A B C : ℝ × ℝ, 0 < area A B C ∧
    ∀ n : ℕ, ∃ t : Fin n → ℝ, Function.Injective t ∧
      ∀ i, 0 < t i ∧ t i < 1 ∧ HasCut A B C (t i) := by
  sorry

end OMA.S_mo_356279
