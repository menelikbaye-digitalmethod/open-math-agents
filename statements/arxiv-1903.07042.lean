import Mathlib

/-!
# Schur-complement reduction of the regularized descriptor system

Karim Cherifi, Volker Mehrmann, and Kamel Hariche,
*Numerical methods to compute a minimal realization of a port-Hamiltonian system*,
Section 3, the reduction to equation (8) and its algebraic constraint.
https://arxiv.org/abs/1903.07042

After the singular value decomposition of the descriptor block, its dynamic
block is invertible, as is the bottom-right block of the state matrix.
Eliminating the algebraic state gives the four displayed reduced matrices.
The equivalence holds pointwise for the states, derivative, input, and output.
-/

namespace OMA.S_arxiv_1903_07042

open Matrix

theorem main : ∀ (d a m : ℕ)
    (S A₁₁ : Matrix (Fin d) (Fin d) ℝ) (A₁₂ : Matrix (Fin d) (Fin a) ℝ)
    (A₂₁ : Matrix (Fin a) (Fin d) ℝ) (A₂₂ : Matrix (Fin a) (Fin a) ℝ)
    (B₁ : Matrix (Fin d) (Fin m) ℝ) (B₂ : Matrix (Fin a) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin d) ℝ) (C₂ : Matrix (Fin m) (Fin a) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ),
    IsUnit S.det → IsUnit A₂₂.det →
    ∀ (x dx : Fin d → ℝ) (w : Fin a → ℝ) (u y : Fin m → ℝ),
      let Ared := S⁻¹ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)
      let Bred := S⁻¹ * (B₁ - A₁₂ * A₂₂⁻¹ * B₂)
      let Cred := C₁ - C₂ * A₂₂⁻¹ * A₂₁
      let Dred := D - C₂ * A₂₂⁻¹ * B₂
      ((S *ᵥ dx = A₁₁ *ᵥ x + A₁₂ *ᵥ w + B₁ *ᵥ u) ∧
        (0 = A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u) ∧
        (y = C₁ *ᵥ x + C₂ *ᵥ w + D *ᵥ u)) ↔
      ((dx = Ared *ᵥ x + Bred *ᵥ u) ∧
        (w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) ∧
        (y = Cred *ᵥ x + Dred *ᵥ u)) := by
  sorry

end OMA.S_arxiv_1903_07042
