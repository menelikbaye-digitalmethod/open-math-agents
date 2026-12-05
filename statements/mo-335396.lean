import Mathlib

/-! # Is there a version of Ricci Flow for Pseudo-Riemannian Metrics?
https://mathoverflow.net/questions/335396
-/
namespace OMA.S_mo_335396

/-- Principal symbols in signed orthonormal coordinates, using the convention
∂ ↦ ξ: R comes from -2 Ric, W from the linearized DeTurck vector (index
lowered), and D from adding its Lie derivative. -/
theorem main : ∀ (n : ℕ) (ε : Fin n → ℝ),
  (∀ i, ε i = 1 ∨ ε i = -1) →
    let q := fun ξ : Fin n → ℝ => ∑ k, ε k * ξ k ^ 2
    let R := fun (ξ : Fin n → ℝ) (h : Fin n → Fin n → ℝ) i j =>
      ∑ k, ε k * (ξ k ^ 2 * h i j + ξ i * ξ j * h k k -
        ξ i * ξ k * h k j - ξ j * ξ k * h k i)
    let W := fun (ξ : Fin n → ℝ) (h : Fin n → Fin n → ℝ) j =>
      ∑ k, ε k * (ξ k * h k j - (1/2 : ℝ) * ξ j * h k k)
    let D := fun ξ h i j => R ξ h i j + ξ i * W ξ h j + ξ j * W ξ h i
    (∀ ξ h i j, D ξ h i j = q ξ * h i j) ∧
    ((∀ ξ : Fin n → ℝ, ξ ≠ 0 →
      ∀ h : Fin n → Fin n → ℝ, (∀ i j, h i j = h j i) → h ≠ 0 →
        0 < ∑ i, ∑ j, h i j * D ξ h i j) ↔ ∀ i, ε i = 1) ∧
    ((∃ i, ε i = 1) → (∃ j, ε j = -1) → ∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ q ξ = 0) := by sorry

end OMA.S_mo_335396
