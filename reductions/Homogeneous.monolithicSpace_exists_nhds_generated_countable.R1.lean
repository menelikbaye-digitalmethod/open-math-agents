import FormalConjectures.Paper.Homogenous

/-!
Credit: @LordMike

Arhangel'skii: does every nonempty monolithic compact Hausdorff space have a point of countable
character? Split on separability. A separable monolithic space has countable network weight;
in a compact Hausdorff space with a countable network every point has countable character (the
closed neighbourhoods of x missing the closures of network members that avoid x have
intersection the point x, and compactness turns this into a countable neighbourhood basis). The
remaining case, non-separable monolithic compacta, is open.
-/

namespace OMA.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R1

open scoped Topology

/-- The separable case (the space then has a countable network). -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → Homogeneous.MonolithicSpace X → TopologicalSpace.SeparableSpace X →
      ∃ x : X, (𝓝 x).IsCountablyGenerated

/-- The open case: non-separable spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → Homogeneous.MonolithicSpace X → ¬ TopologicalSpace.SeparableSpace X →
      ∃ x : X, (𝓝 x).IsCountablyGenerated

theorem main : H1 → H2 → type_of% @Homogeneous.monolithicSpace_exists_nhds_generated_countable := by
  intro h1 h2 X t h3 h4 h5 h6
  by_cases h : TopologicalSpace.SeparableSpace X
  · exact h1 X t h3 h4 h5 h6 h
  · exact h2 X t h3 h4 h5 h6 h

end OMA.R_Homogeneous_monolithicSpace_exists_nhds_generated_countable_R1
