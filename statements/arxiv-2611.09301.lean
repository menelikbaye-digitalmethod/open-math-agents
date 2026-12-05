import Mathlib

/-!
# Dirichlet determinant recurrence

B. Shapiro, *The enigma of locally Toeplitz matrices. I. Discrete Schrödinger
operators with complex potential*, Section 4.1, equation (4.1).
https://arxiv.org/abs/2611.09301

The leading Dirichlet determinants of the energy matrix obey a second-order
recurrence with the sampled potential on the diagonal. Each leading block
is written in reverse index order, which preserves its determinant.
-/

namespace OMA.S_arxiv_2611_09301

noncomputable def energyBlock (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun i j ↦
    if i.val = j.val then E - V ((k - 1 - i.val : ℕ) / (N : ℝ))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(α : ℂ)
    else 0

theorem main : ∀ (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ),
    0 < N → 0 < α → ContinuousOn V (Set.Icc 0 1) →
    (energyBlock V N α E 0).det = 1 ∧
    (1 ≤ N → (energyBlock V N α E 1).det = E - V 0) ∧
    ∀ k : ℕ, k + 2 ≤ N →
      (energyBlock V N α E (k + 2)).det =
        (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
          (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  sorry

end OMA.S_arxiv_2611_09301
