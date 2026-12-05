import FormalConjectures.Paper.Homogenous

/-!
Credit: @LordMike

Arhangel'skii's Problem 14: every compact Hausdorff space is a continuous image of a homogeneous
compact Hausdorff space. Split on metrizability. A metrizable compact space is empty (the empty
space is its own preimage) or, by the Hausdorff-Alexandroff theorem, a continuous image of the
Cantor space, which is homogeneous. The remaining case, non-metrizable compacta, is open.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1

/-- The metrizable case (the Hausdorff-Alexandroff theorem). -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    TopologicalSpace.MetrizableSpace X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
        Homogeneous.HomogeneousSpace Y ∧ ∃ f : Y → X, Continuous f ∧ f.Surjective

/-- The open case: non-metrizable compact Hausdorff spaces. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    ¬ TopologicalSpace.MetrizableSpace X →
      ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
        Homogeneous.HomogeneousSpace Y ∧ ∃ f : Y → X, Continuous f ∧ f.Surjective

theorem main : H1 → H2 → type_of% @Homogeneous.homogeneousSpace_exists_surjective := by
  intro h1 h2 X t h3 h4
  by_cases h : TopologicalSpace.MetrizableSpace X
  · exact h1 X t h3 h4 h
  · exact h2 X t h3 h4 h

end OMA.R_Homogeneous_homogeneousSpace_exists_surjective_R1
