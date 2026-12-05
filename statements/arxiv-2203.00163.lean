import Mathlib

/-!
The conjecture following Theorem 4 of Deng, Hampton, and Wang.
The angles are ordered in `(-π, π)`. Reflection across the axis of angle zero
pairs each angle with the reverse index. Asymmetry means that the positive masses
are not invariant under this reflection, as in the paper's `m₁ ≠ m₄` criterion.
The exponent `s = 3` is Newtonian, and `s = 2` gives the vortex equation.

Source: https://arxiv.org/abs/2203.00163
-/

namespace OMA.S_arxiv_2203_00163

noncomputable def interaction (s t : ℝ) : ℝ :=
  Real.sin t * (1 / Real.sqrt (2 - 2 * Real.cos t) ^ s - 1)

theorem main : ∀ (N : ℕ), 8 < N → Even N → ∀ (s : ℝ), 0 < s →
    ∃ (θ m : Fin N → ℝ),
      StrictMono θ ∧ (∀ i, θ i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ i, θ i.rev = -θ i ∧ i.rev ≠ i) ∧
      (∀ i, 0 < m i) ∧ (∃ i, m i.rev ≠ m i) ∧
      ∀ i, (∑ j, (if i = j then 0 else interaction s (θ i - θ j)) * m j) = 0 := by
  sorry

end OMA.S_arxiv_2203_00163
