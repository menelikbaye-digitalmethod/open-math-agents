import Mathlib

/-!
# Extending the coordinate gradients on the sphere
Source: https://mathoverflow.net/questions/230618

The gradient of x ↦ ⟪e,x⟫ on the unit sphere is the tangential
projection of e. Its conformal extension is the polynomial field
Y(x) = (1 + ⟪x,x⟫)e/2 - ⟪e,x⟫x. The symmetric part of its
derivative is scalar at every point, in particular in the unit ball.
-/

namespace OMA.S_mo_230618

open scoped InnerProductSpace

noncomputable def extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e x : E) : E :=
  ((1 / 2 : ℝ) * (1 + ⟪x, x⟫_ℝ)) • e - ⟪e, x⟫_ℝ • x

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E),
    ContDiff ℝ ⊤ (extension e) ∧
    (∀ x : E, ⟪x, x⟫_ℝ = 1 → extension e x = e - ⟪e, x⟫_ℝ • x) ∧
    ∀ x u v : E,
      ⟪fderiv ℝ (extension e) x u, v⟫_ℝ + ⟪u, fderiv ℝ (extension e) x v⟫_ℝ =
        -2 * ⟪e, x⟫_ℝ * ⟪u, v⟫_ℝ := by
  sorry

end OMA.S_mo_230618
