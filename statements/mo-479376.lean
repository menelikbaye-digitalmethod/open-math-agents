import Mathlib

namespace OMA.S_mo_479376

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsConvexBody (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- An ellipse here includes its interior and boundary. -/
def IsEllipse (E : Set Plane) : Prop :=
  ∃ e : Plane ≃ᵃ[ℝ] Plane, E = e '' Metric.closedBall (0 : Plane) 1

def HasNoEllipseBetween (K L : Set Plane) : Prop :=
  ¬ ∃ E : Set Plane, IsEllipse E ∧ K ⊆ E ∧ E ⊆ L

def IsOriginSymmetric (K : Set Plane) : Prop :=
  ∀ x : Plane, x ∈ K ↔ -x ∈ K

/-- MathOverflow 479376. Can one place an affine copy of K inside L with no
intermediate ellipse? The second part is the linear version for bodies
centrally symmetric about the origin. -/
theorem main :
    (∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K → ¬ IsEllipse L →
      ∃ e : Plane ≃ᵃ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L) ∧
    (∀ K L : Set Plane, IsConvexBody K → IsConvexBody L → ¬ IsEllipse K → ¬ IsEllipse L →
      IsOriginSymmetric K → IsOriginSymmetric L →
      ∃ e : Plane ≃ₗ[ℝ] Plane, e '' K ⊆ L ∧ HasNoEllipseBetween (e '' K) L) := by
  sorry

end OMA.S_mo_479376
