import Mathlib

/-! # For METRIZABLE spaces, do the Banach classes and Baire classes coincide?
Source: https://mathoverflow.net/questions/68586

This formalizes the extension of the given metric-case theorem, retaining all
its other hypotheses. It is a uniform transfer principle for topologically
defined classes of maps. Thus it applies to the Baire and Banach hierarchies,
without choosing an indexing convention: pointwise limits, continuity, and
Borel operations use the topologies, not a particular compatible distance.
-/

namespace OMA.S_mo_68586

universe u v w

/-- An indexed classification of maps depending on source and target topologies. -/
abbrev Hierarchy (I : Type w) := ∀ (X : Type u) (Y : Type v), TopologicalSpace X → TopologicalSpace Y → I → Set (X → Y)

theorem main : ∀ {I : Type w} (Baire Banach : Hierarchy.{u,v,w} I)
    (H : ∀ (X : Type u) (Y : Type v), TopologicalSpace X → TopologicalSpace Y → Prop),
    (∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y],
      H X Y inferInstance inferInstance → ∀ i, Baire X Y inferInstance inferInstance i = Banach X Y inferInstance inferInstance i) →
    ∀ (X : Type u) (Y : Type v) [tx : TopologicalSpace X] [ty : TopologicalSpace Y]
      [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y],
      H X Y tx ty → ∀ i, Baire X Y tx ty i = Banach X Y tx ty i := by sorry

end OMA.S_mo_68586
