import Mathlib

/-!
# Affine decoupling of a quadratic program with one equality

Licheng Zhao, Rui Zhou, and Wenqiang Pu, *An Efficient and Globally Optimal
Algorithm for Nonconvex QCQP with One Equality Constraint*, Theorem 2.
https://arxiv.org/abs/2506.03692

The simultaneous diagonalization factors are an invertible matrix T and a
diagonal D. Translating Tᵀx by T⁻¹b₁ gives a bijective change of variables,
turning the equality into a sphere and the objective into a diagonal
quadratic with an explicit additive constant.
-/

open Matrix

namespace OMA.S_arxiv_2506_03692

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : (Matrix ι ι ℝ)ˣ) (a b₀ b₁ : ι → ℝ) (c₀ c₁ : ℝ)
    (A₀ A₁ : Matrix ι ι ℝ),
    A₀ = (T : Matrix ι ι ℝ) * diagonal a * (T : Matrix ι ι ℝ)ᵀ →
    A₁ = (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ →
    (∃ x, x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = 0) →
    let d := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁
    let e := (↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀
    let y := fun x => (T : Matrix ι ι ℝ)ᵀ *ᵥ x + d
    let c := d ⬝ᵥ d - c₁
    let b := diagonal a *ᵥ d - e
    let k := d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀
    Function.Bijective y ∧ 0 ≤ c ∧
      ∀ x,
        x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
        x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
          y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
  sorry

end OMA.S_arxiv_2506_03692
