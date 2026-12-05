import FormalConjectures.Paper.Homogenous

/-!
Credit: @LordMike

Arhangel'skii's Problem 15: is every homogeneous omega-monolithic compact Hausdorff space first
countable? Split on separability. A separable omega-monolithic space is the closure of a countable
set, hence metrizable, hence first countable. The remaining case, non-separable homogeneous
omega-monolithic compacta, is open.
-/

namespace OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1

/-- The separable case (the space is then the closure of a countable set, so metrizable). -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      TopologicalSpace.SeparableSpace X → FirstCountableTopology X

/-- The open case: non-separable spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      ¬ TopologicalSpace.SeparableSpace X → FirstCountableTopology X

theorem main : H1 → H2 →
    type_of% @Homogeneous.firstCountableTopology_of_countablyMonolithicSpace := by
  intro h1 h2 X t h3 h4 h5 h6
  by_cases h : TopologicalSpace.SeparableSpace X
  · exact h1 X t h3 h4 h5 h6 h
  · exact h2 X t h3 h4 h5 h6 h

end OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1
