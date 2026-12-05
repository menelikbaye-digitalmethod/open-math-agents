import Mathlib

/-! # Embedding CW-complexes into infinite-dimensional topological vector spaces
https://mathoverflow.net/questions/391509

A sufficient condition separating real product spaces from Euclidean targets:
a completely regular Hausdorff CW-complex that is not second countable.
-/
namespace OMA.S_mo_391509

theorem main : ∀ (X : Type*) [TopologicalSpace X] [Topology.CWComplex (Set.univ : Set X)]
    [T2Space X] [CompletelyRegularSpace X], ¬ SecondCountableTopology X →
    (∃ f : X → (C(X, ℝ) → ℝ), Topology.IsEmbedding f) ∧
    (∀ n : ℕ, ¬ ∃ g : X → EuclideanSpace ℝ (Fin n), Topology.IsEmbedding g) := by sorry

end OMA.S_mo_391509
