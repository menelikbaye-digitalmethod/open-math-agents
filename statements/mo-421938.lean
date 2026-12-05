import Mathlib

/-! For the one-dimensional half-line, the reflected Gaussian kernel has zero boundary value and is strictly positive in the interior. The heat equation and the full semigroup representation are not formalized here.
Source: https://mathoverflow.net/questions/421938
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_421938
theorem main : ∀ (x y t : ℝ), 0 < x → 0 < y → 0 < t →
  let k : ℝ → ℝ → ℝ := fun a b =>
    (Real.exp (-(a - b) ^ 2 / (4 * t)) - Real.exp (-(a + b) ^ 2 / (4 * t))) / Real.sqrt (4 * Real.pi * t)
  k 0 y = 0 ∧ 0 < k x y := by sorry
end OMA.S_mo_421938