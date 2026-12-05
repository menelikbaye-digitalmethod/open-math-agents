import Mathlib

/-!
# Normalization of the first power-law waiting-time density

Manabu Machida, *The radiative transport equation with waiting time and its diffusion
approximation with a time-fractional derivative*, Section 2, first waiting-time example.
https://arxiv.org/abs/2501.01976

For the first explicit waiting-time law, the stated cumulative distribution starts
at zero and differentiates to the stated density on positive times. The total mass
on the positive half-line is one.
-/

open MeasureTheory

namespace OMA.S_arxiv_2501_01976

noncomputable def cumulative (α γ t : ℝ) : ℝ :=
  1 - 1 / (1 + t / γ) ^ α

noncomputable def density (α γ t : ℝ) : ℝ :=
  (α / γ) / (1 + t / γ) ^ (1 + α)

theorem main : ∀ (α γ : ℝ), 0 < α → α < 1 → 0 < γ →
    cumulative α γ 0 = 0 ∧
    (∀ t > 0, HasDerivAt (cumulative α γ) (density α γ t) t) ∧
    MeasureTheory.IntegrableOn (density α γ) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), density α γ t) = 1 := by
  sorry

end OMA.S_arxiv_2501_01976
