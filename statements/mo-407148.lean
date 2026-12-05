import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_407148

/-- Quadratic form associated with an `n × n` real matrix `M`. -/
def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j

/-- Uniform symmetric Loewner bounds `α I ⪯ M(t) ⪯ β I` for all `t ≥ 0`. -/
def UniformlyPosDef {n : ℕ} (α β : ℝ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < α ∧ α ≤ β ∧
  ∀ t : ℝ, 0 ≤ t →
    (M t).transpose = M t ∧
    ∀ v : Fin n → ℝ,
      α * (∑ i : Fin n, (v i) ^ 2) ≤ quadForm (M t) v ∧
      quadForm (M t) v ≤ β * (∑ i : Fin n, (v i) ^ 2)

/-- A classical solution `(q, p)` for `t ≥ 0` of the block linear time-varying system
`q' = p`, `p' = -γ M(t) q - γ p`. -/
def IsLTVSolution {n : ℕ} (γ : ℝ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q p : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n,
    HasDerivAt (fun s => q s i) (p t i) t ∧
    HasDerivAt (fun s => p s i) (-γ * (∑ j : Fin n, M t i j * q t j) - γ * p t i) t

/-- MathOverflow #407148 (Stability test for LTV systems by differential Lyapunov inequalities):
Consider the linear time-varying system `x' = A(t) x` with block matrix
`A(t) = [[0, I], [-γ M(t), -γ I]]`, where `γ > 0`, `M(t)` is continuously differentiable and
symmetric, and `0 ≺ α I ⪯ M(t) ⪯ β I` for all `t ≥ 0`. Must every solution `x(t) = (q(t), p(t))`
converge to `0` as `t → ∞`? -/
theorem main :
    ∀ (n : ℕ) (_hn : 0 < n) (γ α β : ℝ) (_hγ : 0 < γ)
      (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_hM_smooth : ∀ i j : Fin n, ContDiff ℝ 1 (fun t => M t i j))
      (_hM_pos : UniformlyPosDef α β M)
      (q p : ℝ → Fin n → ℝ)
      (_hsol : IsLTVSolution γ M q p),
      Tendsto q atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  sorry

end OMA.S_mo_407148
