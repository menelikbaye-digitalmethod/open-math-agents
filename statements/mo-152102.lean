import Mathlib

/-!
# What is the longest algebraic curve?

Source: https://mathoverflow.net/questions/152102
Credit: @ssepic

The question (as asked): let `Ω ⊂ ℝ²` be a convex body and let `L(d)` be the maximum, over all
curves `C` of degree `d`, of the length of `C ∩ Ω`. Is `L(d) ≤ d P(E) / 2`, where `P(E)` is the
perimeter of the longest ellipse inscribed in `Ω`?

`main` states the affirmative answer, for every convex body and every degree `d ≥ 1`.

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)`; length is the one-dimensional Hausdorff measure `μH[1]`
  (for a rectifiable curve this is its arc length).
* A convex body is a compact convex set with nonempty interior.
* A (real plane algebraic) curve of degree `d` is the real zero set of a polynomial
  `p ∈ ℝ[x, y]` of total degree `d`; `d ≥ 1`, so `p ≠ 0`.
* An ellipse is the image of the unit circle under an invertible affine map of the plane; it is
  inscribed in `Ω` when it is contained in `Ω`. `P(E)` is the supremum of the perimeters of the
  ellipses inscribed in `Ω` (the perimeter of the "longest" one), and the question's maximum
  `L(d)` is likewise read as a supremum. The inequality is stated pointwise
  for every curve, which is equivalent to `sup ≤ d P(E) / 2`. Values are in `ℝ≥0∞`.
-/

namespace OMA.S_mo_152102

open MeasureTheory
open scoped ENNReal

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A convex body: compact, convex, with nonempty interior. -/
def IsConvexBody (Ω : Set Plane) : Prop :=
  Convex ℝ Ω ∧ IsCompact Ω ∧ (interior Ω).Nonempty

/-- The real zero set in the plane of a bivariate real polynomial. -/
def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set Plane :=
  {x | MvPolynomial.eval (fun i => x i) p = 0}

/-- `E` is an ellipse: the image of the unit circle under an invertible affine map. -/
def IsEllipse (E : Set Plane) : Prop :=
  ∃ (A : Plane ≃L[ℝ] Plane) (c : Plane), E = (fun x => A x + c) '' Metric.sphere 0 1

/-- The perimeter of the longest ellipse inscribed in `Ω`. -/
noncomputable def longestInscribedEllipsePerimeter (Ω : Set Plane) : ℝ≥0∞ :=
  ⨆ (E : Set Plane) (_ : IsEllipse E) (_ : E ⊆ Ω), μH[1] E

theorem main :
    ∀ Ω : Set Plane, IsConvexBody Ω →
      ∀ d : ℕ, 1 ≤ d → ∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree = d →
        μH[1] (zeroSet p ∩ Ω) ≤ (d : ℝ≥0∞) * longestInscribedEllipsePerimeter Ω / 2 := by
  sorry

end OMA.S_mo_152102
