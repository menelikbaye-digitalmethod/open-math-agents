import Mathlib

/-! # Null sets in abstract Wiener space
Source: https://mathoverflow.net/questions/486039

Negative answer to the Gauss-null question. In fact the counterexample works for every continuous linear map of dense range, so no RKHS compatibility assumption on the map and the outer Gaussian law is needed. Gauss-null means null for *every* nondegenerate Gaussian law on the inner space; nondegeneracy is positive variance in each nonzero dual direction.
-/
namespace OMA.S_mo_486039
open Set MeasureTheory ProbabilityTheory TopologicalSpace

theorem main : ∀ (H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] (i : H →L[ℝ] E), DenseRange i → ∀ (μ : Measure E) [IsGaussian μ], ∃ S : Set H, S.Countable ∧ MeasurableSet S ∧ (∀ (ν : Measure H) [IsGaussian ν], (∀ L : StrongDual ℝ H, L ≠ 0 → 0 < variance L ν) → ν S = 0) ∧ μ (closure (i '' S)) = 1 := by sorry
end OMA.S_mo_486039
