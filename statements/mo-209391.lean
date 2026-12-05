import Mathlib

/-! Source: https://mathoverflow.net/questions/209391 -/

open Topology

namespace OMA.S_mo_209391

def ProperDenseCopy (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f : X → X, IsEmbedding f ∧ DenseRange f ∧ ¬ Function.Surjective f

/-- Compact spaces with proper dense copies are never Hausdorff.
On the naturals with the cofinite topology, the injective, non-surjective
successor map gives such a copy. -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X], ProperDenseCopy X → ¬ T2Space X) ∧
    ProperDenseCopy (CofiniteTopology ℕ) := by sorry

end OMA.S_mo_209391
