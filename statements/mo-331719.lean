import Mathlib

namespace OMA.S_mo_331719

/-- https://mathoverflow.net/questions/331719
The nonlinear shear (z,w)↦(z,w+z²) and its inverse are entire, fix the
origin, and have identity derivative there. Their composition is the identity,
so this is an explicit nontrivial case of the question, not a general proof.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let F : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, z.2 + z.1 ^ 2)
    let φ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, z.2 - z.1 ^ 2)
    Differentiable ℂ F ∧ Differentiable ℂ φ ∧
    F 0 = 0 ∧ φ 0 = 0 ∧
    fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (ℂ × ℂ) ∧
    fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (ℂ × ℂ) ∧
    ∀ z, F (φ z) = z ∧ φ (F z) = z := by
  sorry

end OMA.S_mo_331719