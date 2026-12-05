import Mathlib

namespace OMA.S_mo_415004

/-- MathOverflow 415004, "\"Cyclic vector\" of sequence of operators"
https://mathoverflow.net/questions/415004

Let `𝒮 ⊆ B(E)` be a set of injective bounded operators on a Banach space `E`. Suppose that for each
`x ∈ E` the set `{T x | T ∈ 𝒮}` is contained in a finite-dimensional subspace of `E`. Then `𝒮` is
contained in a finite-dimensional subspace of `B(E)`. We state this claim (complex scalars). -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (S : Set (E →L[ℂ] E)), (∀ T ∈ S, Function.Injective T) →
    (∀ x : E, ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ T ∈ S, T x ∈ V) →
    ∃ W : Submodule ℂ (E →L[ℂ] E), FiniteDimensional ℂ W ∧ S ⊆ W := by
  sorry

end OMA.S_mo_415004
