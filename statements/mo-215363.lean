import Mathlib
/-! # Cardinality based results in Topological Vector Spaces?
Source: https://mathoverflow.net/questions/215363
A useful density restriction weaker than separability: in a first-countable Hausdorff real TVS, density at most κ implies cardinality at most κ^ℵ₀. In particular, taking κ to be the continuum bounds the space's cardinality by the continuum without requiring separability.
-/
namespace OMA.S_mo_215363
open Cardinal Set
 theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FirstCountableTopology V] (κ : Cardinal),
    (∃ D : Set V, Dense D ∧ Cardinal.mk D ≤ κ) →
    Cardinal.mk V ≤ κ ^ Cardinal.aleph0 := by sorry
end OMA.S_mo_215363
