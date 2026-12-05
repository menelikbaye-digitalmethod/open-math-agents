import Mathlib
/-! # Interior gradient estimate of mean curvature equation
https://mathoverflow.net/questions/316721

Use orthonormal graph coordinates with vertical direction the last coordinate.
The vertical component of the upward graph unit normal is `1 / slope`.
-/
namespace OMA.S_mo_316721
open Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def slope {n} (w : ℝ → E n → ℝ) (t : ℝ) (y : E n) := Real.sqrt (1 + ‖fderiv ℝ (w t) y‖ ^ 2)
noncomputable def eta {n} (w : ℝ → E n → ℝ) (b t : ℝ) (y : E n) := Real.exp (64 * n * b^2 * max (w t y / (2*b) + 1 - ‖y‖^2) 0) - 1
noncomputable def A {n} (w : ℝ → E n → ℝ) := ⨆ y : Metric.ball (0 : E n) 1, slope w 0 y
noncomputable def B {n} (w : ℝ → E n → ℝ) (T : ℝ) := ⨆ t : Icc 0 T, -w t 0

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (T : ℝ) (w : ℝ → E n → ℝ), 0 < T → (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (w t)) → (∀ y, Continuous (fun t => w t y)) → (∀ t ∈ Icc 0 T, ∀ y : E n, ‖y‖ ≤ 1 → w t y < 0) → BddAbove (range (fun y : Metric.ball (0 : E n) 1 => slope w 0 y)) → (∀ b > 0, ∀ t ∈ Icc 0 T, ∀ y : E n, ‖y‖ ≤ 1 → eta w b t y * slope w t y ≤ (⨆ z : Metric.closedBall (0 : E n) 1, eta w b 0 z * slope w 0 z) + (4+16*b)*Real.exp (64*n*b^2)) → (∀ b > 0, ∀ t ∈ Icc 0 T, (Real.exp (64*n*b^2 * max (w t 0 / (2*b)+1) 0)-1)*slope w t 0 ≤ Real.exp (64*n*b^2)*(A w+4+16*b)) ∧ ∀ t ∈ Icc 0 T, slope w t 0 ≤ C₁ * A w * Real.exp (C₂ * (B w T)^2) := by sorry
end OMA.S_mo_316721
