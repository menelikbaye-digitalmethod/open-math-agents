import Mathlib

/-!
# Miura images of the KP-II kink

Lorenzo Pompili, *On the Bäcklund transform and the stability of the line soliton
of the KP-II equation on ℝ²*, Section 1, equation labeled miura-maps-kink-to-soliton.
https://arxiv.org/abs/2412.12530

The kink of scale λ has two images under the Miura maps. For the y-independent
profile the transverse antiderivative is zero, and the two images are the zero
profile and the negative line soliton.
-/

namespace OMA.S_arxiv_2412_12530

noncomputable def kink (lam x : ℝ) : ℝ := lam * Real.tanh (lam * x)

noncomputable def soliton (lam x : ℝ) : ℝ := -2 * lam ^ 2 / Real.cosh (lam * x) ^ 2

noncomputable def miuraMinus (lam : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(-deriv v x - v x ^ 2 + lam ^ 2)

noncomputable def miuraPlus (lam : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv v x - v x ^ 2 + lam ^ 2)

theorem main : ∀ (lam : ℝ), 0 < lam →
    miuraMinus lam (kink lam) = 0 ∧ miuraPlus lam (kink lam) = soliton lam := by
  sorry

end OMA.S_arxiv_2412_12530
