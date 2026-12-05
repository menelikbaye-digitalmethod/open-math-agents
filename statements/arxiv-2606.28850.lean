import Mathlib

/-!
# The positive turning point for the perturbed soliton

Phan Van Tin, *Orbital Stability of Solitons and Scattering Theory for the
Perturbed Derivative Nonlinear Schrödinger Equation*, positive-root criterion
proved in Lemma 2.2.
https://arxiv.org/abs/2606.28850

The function obtained by factoring the primitive of the profile nonlinearity has
exactly one positive zero under the admissibility conditions of the paper.
At that zero the profile nonlinearity is strictly positive.
-/

namespace OMA.S_arxiv_2606_28850

noncomputable def turning (a b c p t : ℝ) : ℝ :=
  -a - c / 4 * t ^ (2 : ℕ) + t ^ (4 : ℕ) / 16 + (2 * b / (p + 2)) * t ^ p

noncomputable def reaction (a b c p t : ℝ) : ℝ :=
  -a * t - c / 2 * t ^ (3 : ℕ) + 3 / 16 * t ^ (5 : ℕ) + b * t ^ (p + 1)

theorem main : ∀ (ω c b p : ℝ), 0 ≤ b → 4 ≤ p →
    (0 < ω - c ^ (2 : ℕ) / 4 ∨
      (ω - c ^ (2 : ℕ) / 4 = 0 ∧ c = 2 * Real.sqrt ω ∧ 0 < c)) →
    let a := ω - c ^ (2 : ℕ) / 4
    (∃! k : ℝ, 0 < k ∧ turning a b c p k = 0) ∧
    (∀ k > 0, turning a b c p k = 0 → 0 < reaction a b c p k) := by
  sorry

end OMA.S_arxiv_2606_28850
