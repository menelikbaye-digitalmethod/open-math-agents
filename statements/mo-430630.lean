import Mathlib

/-!
# Is each TS-topologizable group TG-topologizable?

Source: https://mathoverflow.net/questions/430630
Credit: @petepp2

A group is TS-topologizable if it admits a non-discrete Hausdorff semigroup topology (multiplication
continuous), and TG-topologizable if it admits a non-discrete Hausdorff group topology
(multiplication and inversion continuous). Every TG-topologizable group is TS-topologizable.

Problem (Bardyla): is every TS-topologizable group TG-topologizable? We state the positive answer.
-/

namespace OMA.S_mo_430630

/-- MathOverflow 430630 (Bardyla's problem): TS-topologizable implies TG-topologizable. -/
theorem main : ∀ (X : Type) [Group X],
    (∃ t : TopologicalSpace X, @T2Space X t ∧ @ContinuousMul X t _ ∧ ¬ @DiscreteTopology X t) →
    ∃ t : TopologicalSpace X, @T2Space X t ∧ @IsTopologicalGroup X t _ ∧ ¬ @DiscreteTopology X t := by
  sorry

end OMA.S_mo_430630
