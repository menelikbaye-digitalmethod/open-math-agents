import FormalConjectures.Paper.Homogenous

/-!
Credit: @LordMike

Arhangel'skii's Problem 16: is the cardinality of every homogeneous omega-monolithic compact
Hausdorff space at most the continuum? Split on separability. A separable omega-monolithic space
is the closure of a countable set, hence a compact metrizable space, hence a continuous image of
the Cantor space (or empty), so it has at most continuum many points. The remaining case,
non-separable homogeneous omega-monolithic compacta, is open.
-/

namespace OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1

open scoped Cardinal

/-- The separable case (the space is then compact metrizable). -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      TopologicalSpace.SeparableSpace X → #X ≤ 𝔠

/-- The open case: non-separable spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
      ¬ TopologicalSpace.SeparableSpace X → #X ≤ 𝔠

theorem main : H1 → H2 → type_of% @Homogeneous.countablyMonolithicSpace_card_lt := by
  intro h1 h2 X t h3 h4 h5 h6
  by_cases h : TopologicalSpace.SeparableSpace X
  · exact h1 X t h3 h4 h5 h6 h
  · exact h2 X t h3 h4 h5 h6 h

end OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1
