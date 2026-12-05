import Mathlib

open scoped Matrix

namespace OMA.S_mo_348654

/-- Rotation about the third coordinate axis. -/
noncomputable def axisRotation (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- https://mathoverflow.net/questions/348654
Rotations about a common axis have a continuous path of commuting
orientation-preserving orthogonal matrices from the identity to any chosen
pair. This is a special family; the sphere's symplectic structure and the
general commuting-pair question are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ α β : ℝ,
    Continuous (fun t : ℝ => axisRotation (t * α)) ∧
    Continuous (fun t : ℝ => axisRotation (t * β)) ∧
    axisRotation 0 = 1 ∧
    (∀ t, (axisRotation (t * α))ᵀ * axisRotation (t * α) = 1 ∧
      (axisRotation (t * α)).det = 1 ∧
      (axisRotation (t * β))ᵀ * axisRotation (t * β) = 1 ∧
      (axisRotation (t * β)).det = 1 ∧
      axisRotation (t * α) * axisRotation (t * β) = axisRotation (t * β) * axisRotation (t * α)) := by
  sorry

end OMA.S_mo_348654