import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_459901

abbrev Dual (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

/-- The metric is supplied separately, so continuity of the linear
functionals continues to refer to the given norm on X. -/
def MatchesPointwiseConvergence (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : MetricSpace (Dual X)) : Prop :=
  ∀ (φ : ℕ → Dual X) (ψ : Dual X),
    Tendsto (fun n => @dist (Dual X) d.toDist (φ n) ψ) atTop (𝓝 0) ↔
      ∀ x : X, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))

/-- MathOverflow 459901. The proposed obstruction to a metric with exactly
the pointwise-convergent sequences on the continuous dual. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      Cardinal.aleph0 < Module.rank ℝ X →
      ¬ ∃ d : MetricSpace (Dual X), MatchesPointwiseConvergence X d := by
  sorry

end OMA.S_mo_459901
