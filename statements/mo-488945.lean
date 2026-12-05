import Mathlib
/-! # Failure of the Japanese-bracket bound for Littlewood–Paley blocks
https://mathoverflow.net/questions/488945

For a real even nonnegative smooth annular symbol, write the inverse Fourier kernel using cosine (the sine part vanishes). Already on the real line, each fixed block violates any proposed constant on smooth compactly supported functions. -/
namespace OMA.S_mo_488945
noncomputable def kernel (m : ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (2:ℝ)^j * ∫ ξ : ℝ, m ξ * Real.cos (2 * Real.pi * (2:ℝ)^j * ξ * t)
noncomputable def block (m : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) := ∫ y : ℝ, kernel m j (x-y) * f y
theorem main : ∀ (m : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) m → (∀ ξ, m (-ξ) = m ξ) → (∀ ξ, 0 ≤ m ξ) → (∃ ξ, m ξ ≠ 0) → (∀ ξ, |ξ| < 1/2 ∨ 2 < |ξ| → m ξ = 0) → ∀ (α : ℝ), 0 < α → ∀ (j : ℕ) (C : ℝ), ∃ (f : ℝ → ℝ) (x : ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f ∧ C * (2:ℝ)^((j:ℝ)*α) * |block m j f x| < |block m j (fun y => (1+y^2)^(α/2) * f y) x| := by sorry
end OMA.S_mo_488945
