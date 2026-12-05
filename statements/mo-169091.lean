import Mathlib

/-! Source: https://mathoverflow.net/questions/169091 -/

open scoped Pointwise

namespace OMA.S_mo_169091

/-- A weak-star closed cone and a finite-dimensional subspace of the dual
have weak-star closed sum if they intersect only at the origin.
The map (T) parametrizes the subspace. -/
theorem main : ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] WeakDual ℝ X) (C : Set (WeakDual ℝ X)),
    Function.Injective T → IsClosed C →
    (∀ (r : ℝ), 0 < r → ∀ c ∈ C, r • c ∈ C) →
    (∀ c ∈ C, c ∈ Set.range T → c = 0) →
    IsClosed (C + Set.range T) := by sorry

end OMA.S_mo_169091
