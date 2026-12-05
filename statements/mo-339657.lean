import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Separation.Regular

/-!
# Embedding of regular spaces in countably compact Hausdorff spaces

Source: https://mathoverflow.net/questions/339657

A regular space is understood in the regular T₁ sense, expressed by Mathlib's
`T3Space`. For every such space, the question asks for a Hausdorff target whose
whole underlying set is countably compact and a topological embedding into it.
-/

namespace OMA.S_mo_339657

universe u

/-- Every regular T₁ space embeds into a countably compact Hausdorff space. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T3Space X],
    ∃ (Y : Type u) (tY : TopologicalSpace Y),
      @T2Space Y tY ∧ @IsCountablyCompact Y tY Set.univ ∧
        ∃ f : X → Y, @Topology.IsEmbedding X Y _ tY f := by sorry

end OMA.S_mo_339657
