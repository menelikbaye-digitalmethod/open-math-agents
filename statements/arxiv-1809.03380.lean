import Mathlib

/-!
# Mean and centered state under affine covariance steering

Kazuhide Okamoto and Panagiotis Tsiotras,
*Optimal Stochastic Vehicle Path Planning Using Covariance Steering*,
Equations (15) and (16) in the proof of Theorem 1.
https://arxiv.org/abs/1809.03380

The stacked dynamics use the matrices A, B and D and the affine feedback
law of Equation (14). The mean of the stacked state depends on the
feedforward vector alone, while the centered state is obtained by applying
the closed-loop matrix to the centered initial state and noise.
-/

namespace OMA.S_arxiv_1809_03380

open MeasureTheory Matrix

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n m r s : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin s) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : Ω → Fin r → ℝ) (W : Ω → Fin s → ℝ) (μ₀ : Fin r → ℝ) (V : Fin m → ℝ)
    (hx : Integrable x₀ P) (hw : Integrable W P)
    (hμ : (∫ ω, x₀ ω ∂P) = μ₀) (hW : (∫ ω, W ω ∂P) = 0) ,
    let Y := fun ω => A *ᵥ (x₀ ω - μ₀) + D *ᵥ W ω
    let U := fun ω => V + K *ᵥ Y ω
    let X := fun ω => A *ᵥ x₀ ω + B *ᵥ U ω + D *ᵥ W ω
    (∫ ω, X ω ∂P) = A *ᵥ μ₀ + B *ᵥ V ∧
      ∀ ω, X ω - (∫ ω', X ω' ∂P) = (1 + B * K) *ᵥ Y ω := by
  sorry

end OMA.S_arxiv_1809_03380
