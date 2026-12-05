import Mathlib

/-!
# Transition widths of a two-dimensional Bakhvalov-type mesh

Chunxiao Zhang and Jin Zhang, *Supercloseness of finite element method for a
singularly perturbed convection-diffusion problem on Bakhvalov-type mesh in 2D*,
Section 2.2, Lemma 2, equation (5).
https://arxiv.org/abs/2303.02564

The transition cell in the exponential layer satisfies a fractional-power
width bound uniform in the perturbation parameter and mesh size. The
nodes are evaluated using (4a) with the parameters of Assumption 2.
-/

namespace OMA.S_arxiv_2303_02564

noncomputable def grading : ℝ := 5 / 2

noncomputable def xLayer (ε β t : ℝ) : ℝ :=
  -(grading * ε / β) * Real.log (1 - 2 * (1 - ε) * t)

theorem main :
    ∀ (β α : ℝ), 0 < β → α ∈ Set.Ioc (0 : ℝ) 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ε : ℝ), 4 ≤ N → Even N → 0 < ε → ε ≤ (N : ℝ)⁻¹ →
        grading * ε / β * Real.log ε⁻¹ ≤ 1 / 2 →
        grading * Real.sqrt ε * Real.log ε⁻¹ ≤ 1 / 4 →
        xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - (N : ℝ)⁻¹) ≤
          C * ε ^ (1 - α) * (N : ℝ) ^ (-α) := by
  sorry

end OMA.S_arxiv_2303_02564
