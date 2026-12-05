import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# Point-wise approximation of the identity in hereditary Lindelof spaces

Source: https://mathoverflow.net/questions/301494

The scalar field is an arbitrary topological field. A topological vector space
has continuous addition and jointly continuous scalar multiplication. Measurability
uses the Borel sigma algebra of the given topology on both copies of the space.
The conclusion says that every subspace is Lindelöf.
-/

namespace OMA.S_mo_301494

universe u v

theorem main :
    ∀ (𝕜 : Type u) [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalDivisionRing 𝕜]
      (X : Type v) [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X],
      (∃ φ : ℕ → X → X,
        (∀ n, Set.Finite (Set.range (φ n))) ∧
        (∀ n, @Measurable X X (borel X) (borel X) (φ n)) ∧
        (∀ x, Filter.Tendsto (fun n => φ n x) Filter.atTop (nhds x))) →
      ∀ s : Set X, IsLindelof s := by
  sorry

end OMA.S_mo_301494
