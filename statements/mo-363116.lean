import Mathlib
/-!
# Subspaces of L_p([0,1]) whose unit ball is compact for the topology of convergence in measure
Source: https://mathoverflow.net/questions/363116
Credit: @Aryan-Poonacha
“I wonder whether there are (well-known or easy) closed and infinite dimensional subspaces
of L_p([0,1]) (1<p<∞) whose unit ball is compact for the topology of convergence in measure.”
The follow-up asking for a characterization and embeddings is omitted. On 2026-11-29 UTC
the source had no accepted answer. The answer and proof here are this submission's own.
The comments identify the neighbourhood issue in the posted answer and cite related work.

L_p([0,1]) is Lp for Lebesgue measure restricted to Icc 0 1, with 1 < p < ⊤. Convergence in measure on a
finite measure space is metrizable, so compactness of the closed unit ball of V is stated as sequential
compactness: every sequence in the ball has a subsequence converging in measure to a point of the ball.
-/
namespace OMA.S_mo_363116
open MeasureTheory
theorem main : ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    ∃ V : Submodule ℝ (Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))),
      IsClosed (V : Set (Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      ¬ FiniteDimensional ℝ V ∧
      ∀ f : ℕ → Lp ℝ p ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)),
        (∀ n, f n ∈ V ∧ ‖f n‖ ≤ 1) →
        ∃ g ∈ V, ‖g‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendstoInMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
            (fun n => ⇑(f (φ n))) Filter.atTop ⇑g := by
  sorry
end OMA.S_mo_363116
