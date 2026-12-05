import Mathlib

/-!
# Low-distortion maps from the round sphere to the Euclidean plane

Source: https://mathoverflow.net/questions/336823
Credit: @futurum-dev

On an open subset of the round two-sphere, is there a positive, admissible
distortion tolerance for which every smooth map to the plane with that
distortion is locally expanding? The answer is negative on every nonempty
open subset, and the empty set satisfies the requirements vacuously. Admissibility means that at least one such map exists.
Smooth maps on the open set are represented by arbitrary extensions to the
sphere. The round tangent norm is induced by the inclusion into Euclidean space.
-/

namespace OMA.S_mo_336823

open scoped Manifold ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Space) 1

noncomputable def roundNorm (p : Sphere) (v : TangentSpace (𝓡 2) p) : ℝ :=
  ‖mvfderiv (𝓡 2) (fun q : Sphere => (q : Space)) p v‖

def AdmissibleMap (U : Set Sphere) (ε : ℝ) (f : Sphere → Plane) : Prop :=
  ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U ∧ ∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
    (1 - ε) * roundNorm p v ≤ ‖mvfderiv (𝓡 2) f p v‖ ∧
    ‖mvfderiv (𝓡 2) f p v‖ ≤ (1 + ε) * roundNorm p v

theorem main : ∀ (U : Set Sphere), IsOpen U →
    ((∃ ε : ℝ, 0 < ε ∧ (∃ f, AdmissibleMap U ε f) ∧
      ∀ f, AdmissibleMap U ε f → ∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
        roundNorm p v ≤ ‖mvfderiv (𝓡 2) f p v‖) ↔ U = ∅) := by
  sorry

end OMA.S_mo_336823
