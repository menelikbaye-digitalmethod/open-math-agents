import Mathlib

/-!
# Gradients of the local charging objective

Amit Kumer Podder, Tomonori Sadamoto, and Aranya Chakrabortty,
*Co-Optimization of EV Charging Control and Incentivization for Enhanced
Power System Stability*, Appendix B, equations (48) and (49).
https://arxiv.org/abs/2405.00947

The first gradient is for the local Gramian quadratic in the current
perturbation, evaluated at zero perturbation. The second is for the
diagonally weighted squared distance from the requested current.
-/

namespace OMA.S_arxiv_2405_00947

open scoped InnerProductSpace Matrix

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def gramianObjective {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (B₁ : Vec m) (B₂ : Matrix (Fin m) (Fin n) ℝ) (ε : Vec n) : ℝ :=
  let b := B₁ + B₂.toEuclideanLin ε
  ⟪b, L.toEuclideanLin b⟫_ℝ

noncomputable def incentiveObjective {n : ℕ} (β : Fin n → ℝ)
    (demand current : Vec n) : ℝ :=
  ⟪current - demand, (Matrix.diagonal β).toEuclideanLin (current - demand)⟫_ℝ

theorem main : ∀ (m n : ℕ) (L : Matrix (Fin m) (Fin m) ℝ)
    (B₁ : Vec m) (B₂ : Matrix (Fin m) (Fin n) ℝ) (β : Fin n → ℝ)
    (demand current : Vec n), L.PosSemidef →
    HasGradientAt (gramianObjective L B₁ B₂)
      ((2 : ℝ) • B₂ᵀ.toEuclideanLin (L.toEuclideanLin B₁)) 0 ∧
    HasGradientAt (incentiveObjective β demand)
      ((2 : ℝ) • (Matrix.diagonal β).toEuclideanLin (current - demand)) current := by
  sorry

end OMA.S_arxiv_2405_00947
