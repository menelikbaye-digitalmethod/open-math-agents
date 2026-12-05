import Mathlib

/-!
# Extension of a vector field to an orthonormal frame for a flat metric

Source: https://mathoverflow.net/questions/278166 (Ali Taghavi, 2017-08-07; CC BY-SA).
Credit: @Toolbloxindex

Given an open subset of the plane and a smooth nowhere-vanishing vector field on it,
the question asks, “Is there a non vanishing vector field $Y$ on $U$ such that the pair $\{X,Y \}$ plays the role of an orthonormal frame for a flat Riemannian metric on $U$?”

Conventions: The plane is Mathlib's real Euclidean space indexed by `Fin 2`. Its standard
tangent trivialization identifies a vector field with a plane-valued map. Fields and metric
coefficients are written as ambient maps with smoothness and all other conditions restricted
to the given open set. Smooth means `ContDiffOn ℝ ∞`. The metric is a smooth field of symmetric
positive-definite continuous bilinear forms. Flatness means that every point has an open
neighborhood on which the metric is the pullback of the Euclidean inner product by a smooth
diffeomorphism onto an open subset of the plane, using `OpenPartialHomeomorph` and `fderiv`.
The frame conditions are the two unit-length equations and the orthogonality equation with
respect to that metric. The open set may be empty or disconnected, and the metric and fields
are defined throughout it.

Not stated here: The simply connected special case as a separate assertion, the unit-length
reformulation, conformal rescaling and the upper-half-plane example, local flow boxes and
the proposed gluing construction, or the comments about completeness and geodesic curves.
-/

namespace OMA.S_mo_278166

open scoped ContDiff

/-- The real Euclidean plane, also used for its tangent vectors in the standard trivialization. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A field of continuous bilinear forms expressed in the standard tangent trivialization. -/
abbrev MetricField := Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ

/-- A Riemannian metric is a smooth field of symmetric positive-definite forms on the open set. -/
def IsRiemannianMetricOn (U : Set Plane) (g : MetricField) : Prop :=
  ContDiffOn ℝ ∞ g U ∧
    ∀ p ∈ U,
      (∀ v w : Plane, g p v w = g p w v) ∧
      (∀ v : Plane, (v ≠ 0 → 0 < g p v v))

/-- The metric agrees locally with the pullback of the Euclidean metric by a smooth chart. -/
def IsFlatOn (U : Set Plane) (g : MetricField) : Prop :=
  ∀ p ∈ U, ∃ e : OpenPartialHomeomorph Plane Plane,
    p ∈ e.source ∧ e.source ⊆ U ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ q ∈ e.source, ∀ v w : Plane,
      g q v w = inner ℝ (fderiv ℝ e q v) (fderiv ℝ e q w)

theorem main :
    ∀ U : Set Plane, (IsOpen U →
      ∀ X : Plane → Plane, ((ContDiffOn ℝ ∞ X U ∧ (∀ p ∈ U, X p ≠ 0)) →
        ∃ Y : Plane → Plane, ContDiffOn ℝ ∞ Y U ∧ (∀ p ∈ U, Y p ≠ 0) ∧
          ∃ g : MetricField, IsRiemannianMetricOn U g ∧ IsFlatOn U g ∧
            ∀ p ∈ U, g p (X p) (X p) = 1 ∧ g p (Y p) (Y p) = 1 ∧
              g p (X p) (Y p) = 0)) := by
  sorry

end OMA.S_mo_278166
