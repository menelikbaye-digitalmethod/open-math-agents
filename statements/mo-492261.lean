import Mathlib

namespace OMA.S_mo_492261

universe u

/-- Sobriety requires existence and uniqueness of generic points.
Mathlib expresses uniqueness through the T₀ axiom. -/
def IsLocallyCompactCountablyBasedSober (X : Type u) [TopologicalSpace X] : Prop :=
  LocallyCompactSpace X ∧ SecondCountableTopology X ∧ T0Space X ∧ QuasiSober X

/-- MathOverflow 492261. Is there a locally compact, countably based sober
space into which every such space embeds as a locally closed subspace? -/
theorem main :
    ∃ (U : Type u) (tU : TopologicalSpace U),
      letI : TopologicalSpace U := tU
      IsLocallyCompactCountablyBasedSober U ∧
        ∀ (X : Type u) (tX : TopologicalSpace X),
          letI : TopologicalSpace X := tX
          IsLocallyCompactCountablyBasedSober X →
          ∃ f : X → U, Topology.IsEmbedding f ∧ IsLocallyClosed (Set.range f) := by
  sorry

end OMA.S_mo_492261
