import Mathlib
/-! # How do conformal maps affect curvature?
https://mathoverflow.net/questions/286178

Use adapted local coordinates with hypersurface x₀=0 and ∂₀ the chosen unit normal along the slice (Fermi coordinates for the original metric). Transport the chart by the diffeomorphism; the target metric coefficients in the transported chart are the pullback coefficients. For either metric the mixed coefficients vanish along the slice, so the Christoffel formula gives IIᵢⱼ = -∂₀gᵢⱼ/(2√g₀₀), with shape operator -∇ν.
-/
namespace OMA.S_mo_286178
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev MetricCoeff (n : ℕ) := E n → Fin (n+1) → Fin (n+1) → ℝ
noncomputable def normalLine (n : ℕ) (t : ℝ) : E n := t • EuclideanSpace.single 0 (1 : ℝ)
noncomputable def principal {n : ℕ} (g : MetricCoeff n) (v : Fin n → ℝ) (k : ℝ) : Prop := v ≠ 0 ∧ ∀ i : Fin n,
 (∑ j : Fin n, (-deriv (fun t => g (normalLine n t) i.succ j.succ) 0 / (2 * Real.sqrt (g 0 0 0))) * v j) = k * ∑ j : Fin n, g 0 i.succ j.succ * v j
theorem main : ∀ (n : ℕ), 0 < n → ∀ (g h : MetricCoeff n) (μ : E n → ℝ),
 (∀ x, (Matrix.PosDef (g x))) → (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ μ → (∀ x, 0 < μ x) →
 (∀ x, x 0 = 0 → g x 0 0 = 1 ∧ ∀ i : Fin n, g x 0 i.succ = 0) →
 (∀ x i j, h x i j = μ x ^ 2 * g x i j) → ∀ (v : Fin n → ℝ) (k : ℝ),
 principal g v k ↔ principal h v ((k - deriv (fun t => μ (normalLine n t)) 0 / μ 0) / μ 0) := by sorry
end OMA.S_mo_286178
