import Mathlib

/-!
# Almost Lipschitz embedding of compact metric measure spaces into Euclidean spaces

Source: https://mathoverflow.net/questions/398367
Credit: @marcusbuffett
-/

namespace OMA.S_mo_398367

open scoped BigOperators

/-- A finite-dimensional affine span is a sufficient condition for the
distance-coordinates map to be injective. In this case its set of bad points
has measure zero for every metric outer measure. -/
theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Set E) (hX : IsCompact X) (x₀ : X)
    [FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1))]
    (m : MeasureTheory.OuterMeasure X) (hm : m.IsMetric),
    ∃ (N : ℕ) (_ : 3 ≤ N) (p : Fin N → X),
      m {x | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = 0 := by
  sorry

end OMA.S_mo_398367
