import Mathlib
namespace OMA.S_mo_366807
/-- Complex Geometric Interpretation of Mordell conjecture.
Source: https://mathoverflow.net/questions/366807

The proposed finiteness of holomorphic maps from the complex line is false:
for every nonempty complex curve there are infinitely many such maps, already
among the constant maps. This applies in particular to compact complex curves
of genus at least two, independently of their arithmetic origin.
-/
theorem main : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ X] [Nonempty X],
    Infinite {f : ℂ → X // ContMDiff (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ ℂ) ⊤ f} := by sorry
end OMA.S_mo_366807
