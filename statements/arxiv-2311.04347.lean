import Mathlib

/-!
# Mellin transform of the gamma weight

Eugenio P. Balanzario, Daniel Eduardo Cárdenas Romero, and Richar Chacón
Serna, *A smooth version of Landau’s explicit formula*, the evaluation
of the Mellin transform of the gamma weight in Section 3.
https://arxiv.org/abs/2311.04347

The Mellin transform of the normalized gamma density of shape α and scale
λ is λ to the power s − 1 times Γ(α + s − 1) divided by Γ(α).
The half-plane of the integral is Re(s) > 1 − α.
-/

namespace OMA.S_arxiv_2311_04347

noncomputable def gammaWeight (α scale t : ℝ) : ℂ :=
  (t : ℂ) ^ ((α : ℂ) - 1) * (Real.exp (-(t / scale)) : ℂ) /
    ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α)

theorem main : ∀ (α scale : ℝ) (s : ℂ), 0 < α → 0 < scale → 1 - α < s.re →
    mellin (gammaWeight α scale) s =
      (scale : ℂ) ^ (s - 1) * Complex.Gamma ((α : ℂ) + s - 1) / Complex.Gamma α := by
  sorry

end OMA.S_arxiv_2311_04347
