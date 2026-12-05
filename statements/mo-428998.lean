import Mathlib

/-!
# Closed subsets of the 2-sphere fixed by an orientation-reversing homeomorphism

Source: https://mathoverflow.net/questions/428998

Call a subset `Z` of the sphere `S^n` ambiently reversible if some orientation-reversing
self-homeomorphism of `S^n` fixes `Z` pointwise. If `Z ⊆ S^2` lies on a Jordan curve `K ⊆ S^2`,
then `Z` is ambiently reversible: by the Jordan-Schoenflies theorem one can reflect the two sides
of `K`. Together with the Denjoy-Riesz theorem this shows that every closed zero-dimensional subset
of `S^2` is ambiently reversible.

Question 2 of the post: let `Z ⊆ S^2` be closed. Is `Z` ambiently reversible if and only if `Z` is
homeomorphic to a subspace of the circle `S^1`? `main` states the answer yes. A disproof is a closed
set `Z ⊆ S^2` for which exactly one of the two conditions holds.

Formalization: `S^2` and `S^1` are the unit spheres of `EuclideanSpace ℝ (Fin 3)` and
`EuclideanSpace ℝ (Fin 2)`. A self-homeomorphism of `S^2` has degree `1` or `-1`, and by the Hopf
degree theorem it has degree `1` exactly when it is homotopic to the identity; so it is
orientation-reversing exactly when it is not homotopic to the identity. Being homeomorphic to a
subspace of `S^1` is the existence of a topological embedding of `Z` into `S^1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_428998

abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1

abbrev S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

def IsOrientationReversing (h : S2 ≃ₜ S2) : Prop :=
  ¬ ContinuousMap.Homotopic (⟨h, h.continuous⟩ : C(S2, S2)) (ContinuousMap.id _)

def IsAmbientlyReversible (Z : Set S2) : Prop :=
  ∃ h : S2 ≃ₜ S2, IsOrientationReversing h ∧ ∀ z ∈ Z, h z = z

theorem main : ∀ Z : Set S2, IsClosed Z →
    (IsAmbientlyReversible Z ↔ ∃ f : Z → S1, Topology.IsEmbedding f) := by
  sorry

end OMA.S_mo_428998
