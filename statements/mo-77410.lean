import Mathlib

/-!
# Image of the Hilbert space under a continuous bijection

Source: https://mathoverflow.net/questions/77410 (Igor Belegradek, 2011-10-06).

Let `f : X → Y` be a continuous bijection from a topological space `X` homeomorphic to a
separable infinite-dimensional Hilbert space `H` onto a separable metrizable space `Y`.
The remark notes that `Y` is path-connected and no countable subset separates `Y`.

`main` formalizes this statement: for any separable infinite-dimensional real Hilbert space `H`,
any topological space `X` homeomorphic to `H`, any separable metric space `Y`, and any continuous
bijection `f : X → Y`, `Y` is path-connected and for every countable subset `C ⊆ Y`, the
complement `Cᶜ` is path-connected and connected.
-/

namespace OMA.S_mo_77410

/-- Every continuous bijection from a space homeomorphic to a separable infinite-dimensional
Hilbert space onto a separable metric space has path-connected image, and the complement of any
countable subset is path-connected and connected. -/
theorem main :
    ∀ (H X Y : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [TopologicalSpace X] [MetricSpace Y]
      [TopologicalSpace.SeparableSpace Y],
      ¬ FiniteDimensional ℝ H →
      (X ≃ₜ H) →
      ∀ f : X → Y, Continuous f → Function.Bijective f →
        IsPathConnected (Set.univ : Set Y) ∧
          ∀ C : Set Y, C.Countable → IsPathConnected Cᶜ ∧ IsConnected Cᶜ := by
  sorry

end OMA.S_mo_77410
