import Mathlib

/-!
# Midpoints of perimeter-bisecting pairs of a convex curve

Source: https://mathoverflow.net/questions/453030
Credit: Sudharsan Rajendiran

For a closed convex curve `C ⊂ ℝ²`, the midpoints of the pairs of points of `C` that bisect
its perimeter trace a closed curve `m(C)`. The area of a curve is the infimum of `μ(S)` over
simply connected `S` containing it, and `r(C)` is the ratio of the area of `m(C)` to the area
enclosed by `C`. The asker asks for `sup r(C)`, computes `r(C) = 1/16` for the equilateral
triangle and suggests that this is the maximum. We state the suggested answer: `r(C) ≤ 1/16`
for every closed convex curve, with equality for the equilateral triangle (so the sup is
`1/16`).

Conventions: a closed convex curve is the frontier of a compact convex set `K ⊆ ℝ²` with
nonempty interior, and its area is `volume K`. Lengths are the `1`-dimensional Hausdorff
measure. For distinct `p, q` on the frontier, the two arcs from `p` to `q` are the parts of the
frontier on the two closed sides of the line through `p` and `q`; the pair bisects the
perimeter when the two arcs have equal length. `m(C)` is the set of midpoints of all such
pairs. The equilateral triangle has vertices `(0, 0)`, `(1, 0)`, `(1/2, √3/2)`.
-/

namespace OMA.S_mo_453030

open MeasureTheory

/-- The plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- `K` is a convex body in the plane. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Signed area of the parallelogram spanned by `q - p` and `x - p`. -/
def cross (p q x : E) : ℝ :=
  (q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0)

/-- The pair `p, q` of points of the frontier of `K` bisects the perimeter. -/
def Bisects (K : Set E) (p q : E) : Prop :=
  p ∈ frontier K ∧ q ∈ frontier K ∧ p ≠ q ∧
    μH[1] (frontier K ∩ {x | 0 ≤ cross p q x}) = μH[1] (frontier K ∩ {x | cross p q x ≤ 0})

/-- The midpoint curve `m(C)`. -/
def midCurve (K : Set E) : Set E :=
  {m | ∃ p q : E, Bisects K p q ∧ m = midpoint ℝ p q}

/-- The area of a set `M`: the infimum of `μ(S)` over simply connected `S ⊇ M`. -/
noncomputable def curveArea (M : Set E) : ENNReal :=
  ⨅ (S : Set E) (_ : M ⊆ S) (_ : SimplyConnectedSpace S), volume S

/-- The equilateral triangle with unit side. -/
def triangle : Set E :=
  convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]}

theorem main :
    (∀ K : Set E, IsConvexBody K → 16 * curveArea (midCurve K) ≤ volume K) ∧
      16 * curveArea (midCurve triangle) = volume triangle := by
  sorry

end OMA.S_mo_453030
