import Mathlib
/-! # Classification of non-archimedean norms on ℝ trivial on ℚ
https://mathoverflow.net/questions/483862

Parameter space in the rational linear dual of the logarithmic real line, cut out by homogeneous linear equations and pairs of half-space conditions.
-/
namespace OMA.S_mo_483862
noncomputable def candidate (L : ℝ →ₗ[ℚ] ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (L (Real.log x))
def IsNorm (N : ℝ → ℝ) : Prop :=
  N 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < N x) ∧
  (∀ x y, N (x*y) = N x * N y) ∧
  (∀ x y, N (x+y) ≤ max (N x) (N y)) ∧
  (∀ q : ℚ, q ≠ 0 → N q = 1)
theorem main : ∀ (N : ℝ → ℝ), IsNorm N ↔
  ∃! L : ℝ →ₗ[ℚ] ℝ, (∀ q : ℚ, q ≠ 0 → L (Real.log (q : ℝ)) = 0) ∧
    (∀ t : ℝ, t ≠ 0 → 1+t ≠ 0 → L (Real.log t) ≤ 0 → L (Real.log (1+t)) ≤ 0) ∧ N = candidate L := by sorry
end OMA.S_mo_483862
