import Mathlib

/-!
# Do the $\ell^{\infty}$ and $\ell^1$ norms yield minimal doubling constants amongst all norms on $\mathbb{R}^n$?

Source: https://mathoverflow.net/questions/476803
Credit: @Aryan-Poonacha

Main Curiosity: Does $d_{\infty}$ achieve the smallest doubling constants amongst all metrics induced by norms on $\mathbb{R}^n$.
Balls are closed, as required by the source value of 2^n for the sup norm. Compare all admissible covering bounds C using their ceilings: this also gives the usual minimum integer cover count (real C with the ceiling convention need not have a least value). The bonus about equivalent metrics and the title’s reference to the 1-norm are omitted. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_476803

/-- Every closed ball of radius `2 * r` is covered by at most `k` closed balls of radius `r`. -/
def CoversWith (X : Type) [PseudoMetricSpace X] (k : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → ∃ S : Finset X, S.card ≤ k ∧
    Metric.closedBall x (2 * r) ⊆ ⋃ s ∈ S, Metric.closedBall s r

theorem main : ∀ (n : ℕ) (hn : 0 < n) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n) (C : ℝ) (hC : 0 < C) (hk : CoversWith E ⌈C⌉₊),
    CoversWith (Fin n → ℝ) ⌈C⌉₊ := by
  sorry

end OMA.S_mo_476803
