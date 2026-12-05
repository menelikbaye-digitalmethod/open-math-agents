import Mathlib

namespace OMA.S_mo_150125

/-- For concentric round annuli of radii (1,2) and (2,4), dilation by 2
is a smooth equivariant diffeomorphism with inverse dilation by 1/2. It
commutes with every linear isometry, hence with rotations and reflections.
This proves a special case, not the general annulus question.

Source: https://mathoverflow.net/questions/150125
Formalization: Smoothness, inverse equations, shell membership and
commutation are shown in every real normed vector space. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : E ≃ₗᵢ[ℝ] E),
    ContDiff ℝ ⊤ (fun x : E => (2:ℝ) • x) ∧
    ContDiff ℝ ⊤ (fun x : E => (1/2:ℝ) • x) ∧
    (∀ x : E, (1<‖x‖ ∧ ‖x‖<2) ↔ (2<‖(2:ℝ) • x‖ ∧ ‖(2:ℝ) • x‖<4)) ∧
    (∀ x : E, (1/2:ℝ) • ((2:ℝ) • x) = x) ∧
    (∀ x : E, (2:ℝ) • ((1/2:ℝ) • x) = x) ∧
    (∀ x : E, O ((2:ℝ) • x) = (2:ℝ) • O x) := by
  sorry

end OMA.S_mo_150125