import Mathlib

/-!
# Elementary symmetric expansion of the universal Jacobian factor

Drew Johnson, Dragos Oprea and Rahul Pandharipande,
*Rationality of descendent series for Hilbert and Quot schemes of surfaces*,
Section 3.2.3, the identity in footnote 12 to equation (35).
https://arxiv.org/abs/2002.05861

For q(t) = -t/((1-t) ∏ᵢ (1-xᵢt)), the universal factor
-(q(t)/t)⁻² q'(t) expands as 1 - e₂t² + 2e₃t³ - 3e₄t⁴ + ⋯.
The elementary symmetric functions of 1,x₁,…,xₗ are written as sums
over subsets of the corresponding size. The equality is evaluated on
the domain of the rational expressions.
-/

namespace OMA.S_arxiv_2002_05861

noncomputable def denominator {l : ℕ} (x : Fin (l + 1) → ℝ) (t : ℝ) : ℝ :=
  ∏ i, (1 - x i * t)

noncomputable def parameter {l : ℕ} (x : Fin (l + 1) → ℝ) (t : ℝ) : ℝ :=
  -t / denominator x t

theorem main :
    ∀ {l : ℕ} (x : Fin (l + 1) → ℝ) (t : ℝ),
      x 0 = 1 → t ≠ 0 → denominator x t ≠ 0 →
      -((parameter x t / t) ^ 2)⁻¹ * deriv (parameter x) t =
        ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
          (1 - (s.card : ℝ)) * ((∏ i ∈ s, -x i) * t ^ s.card) := by
  sorry

end OMA.S_arxiv_2002_05861
