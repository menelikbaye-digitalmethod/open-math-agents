import Mathlib

/-! # Restrictions on pointed lifts of isometries
Source: https://mathoverflow.net/questions/392069
-/

namespace OMA.S_mo_392069

/-- A compact Riemannian example, specified in the round-sphere model:
the base is the antipodal quotient of the round three-sphere (real projective
three-space), with its round quotient metric. An orthogonal transformation
commuting with the antipodal involution induces a round isometry of the base.
Fixing the two lifts of the basepoint expresses the pointed lift and the
trivial action on the fundamental group, identified with the deck group. -/
theorem main :
    let E := EuclideanSpace ℝ (Fin 4)
    ∃ (A : E ≃ₗᵢ[ℝ] E) (b x : Metric.sphere (0 : E) 1),
      A (b : E) = (b : E) ∧ A (-(b : E)) = -(b : E) ∧
      A (x : E) = -(x : E) ∧ -(x : E) ≠ (x : E) := by
  sorry

end OMA.S_mo_392069
