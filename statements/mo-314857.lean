import Mathlib
/-!
# A continuous degree-minus-one field on all of ℝ³
The question asks whether a nonzero stationary Navier–Stokes solution on
all of ℝ³ can satisfy u(cx)=c⁻¹u(x). Regardless of the PDE, such a
homogeneous vector field must vanish if it is continuous at the origin.
This does not exclude solutions singular at the origin.
Source: https://mathoverflow.net/questions/314857
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_314857
abbrev V := Fin 3 → ℝ

theorem main : ∀ u : V → V, ContinuousAt u 0 →
  (∀ (c : ℝ), 0<c → ∀ x, u (c • x) = c⁻¹ • u x) → ∀ x, u x = 0 := by sorry
end OMA.S_mo_314857