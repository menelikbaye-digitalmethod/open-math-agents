import Mathlib
/-! # Hochschild cohomology of a path algebra as simplicial cohomology
https://mathoverflow.net/questions/454429

Necessary degree-zero instance of the proposed realization, for the one-loop graph:
its paths are indexed by length, with concatenation adding lengths, so its complex
path algebra is ℂ[X]. Its degree-zero Hochschild cohomology is its center, the
whole algebra. Ordinary simplicial zero-cocycles are precisely functions constant
on each connected component, with no zero-coboundaries. We allow *any* type of
components, even without requiring a construction from the graph.
-/
namespace OMA.S_mo_454429
theorem main : ∃ C : Type, Nonempty (Polynomial ℂ ≃ₗ[ℂ] (C → ℂ)) := by sorry
end OMA.S_mo_454429
