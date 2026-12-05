import Mathlib

namespace OMA.S_mo_440773

/-- The topological inference suggested in the question: a real-valued function
    constant on connected components has finite range when the space has finitely
    many connected components. Finiteness of the representation space's components
    and constancy of representation volume are not established here.
    Source: https://mathoverflow.net/questions/440773
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [Finite (ConnectedComponents X)]
    (f : X → ℝ),
    (∀ x y, x ∈ connectedComponent y → f x = f y) → (Set.range f).Finite := by
  sorry

end OMA.S_mo_440773