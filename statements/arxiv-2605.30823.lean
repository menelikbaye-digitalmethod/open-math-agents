import Mathlib

/-!
# Minimising `xᵀAx - (bᵀx)²` on an affine hyperplane

Source: https://arxiv.org/abs/2605.30823, Lemma A.1 (Chen Ruosi, Jian Huaiyu, Tu Xushan and
Zhou Xingchen, "Regularity for convex viscosity solutions of sigma-2 Equation")

Let `A` be a real symmetric positive definite `n × n` matrix, `b, d ∈ ℝⁿ` with `d ≠ 0`, and
`c ∈ ℝ`. Consider `q(x) = xᵀAx - (bᵀx)²` on the hyperplane `dᵀx = c`, and put
`α = bᵀA⁻¹b`, `β = bᵀA⁻¹d`, `γ = dᵀA⁻¹d`, `η = 1 - α + β²/γ`. Then `γ > 0`, and

1. `q` is bounded below on the hyperplane if and only if `η > 0`, or `η = 0` and `βc = 0`;
2. if `η > 0`, the minimum value of `q` on the hyperplane is `c²(1 - α)/(γ(1 - α) + β²)`;
   if `η = 0` and `βc = 0`, the minimum value is `c²/γ`.

Modelling notes. Vectors are functions `Fin n → ℝ`, and `xᵀAy` is `x ⬝ᵥ A *ᵥ y`. The paper
writes `min` and its proof exhibits a minimiser, so `minimum value` is stated as `IsLeast` of
the set of values of `q` on the hyperplane (the value is attained). Bounded below is
`BddBelow` of the same set. This is the auxiliary lemma of the appendix, not the regularity
theorem of the paper, and no open question of the paper is stated here.
-/

namespace OMA.S_arxiv_2605_30823

open Matrix

/-- The quadratic `q(x) = xᵀAx - (bᵀx)²`. -/
def q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x - (b ⬝ᵥ x) ^ 2

/-- The set of values of `q` on the affine hyperplane `dᵀx = c`. -/
def values {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) (c : ℝ) : Set ℝ :=
  q A b '' {x : Fin n → ℝ | d ⬝ᵥ x = c}

/-- Lemma A.1: boundedness and the minimum value of `q` on the hyperplane `dᵀx = c`. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef → ∀ (b d : Fin n → ℝ), d ≠ 0 →
    ∀ (c : ℝ),
    let α : ℝ := b ⬝ᵥ A⁻¹ *ᵥ b
    let β : ℝ := b ⬝ᵥ A⁻¹ *ᵥ d
    let γ : ℝ := d ⬝ᵥ A⁻¹ *ᵥ d
    let η : ℝ := 1 - α + β ^ 2 / γ
    0 < γ ∧
    (BddBelow (values A b d c) ↔ (0 < η ∨ (η = 0 ∧ β * c = 0))) ∧
    (0 < η → IsLeast (values A b d c) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2))) ∧
    (η = 0 ∧ β * c = 0 → IsLeast (values A b d c) (c ^ 2 / γ)) := by
  sorry

end OMA.S_arxiv_2605_30823
