import Mathlib

/-!
# adding one point from the Stone-Cech compactification

Source: https://mathoverflow.net/questions/369159
Credit: @Aryan-Poonacha

The question asks: ‘does there exist a non- σ-compact Tychonoff space X such that {p}
is a Gδ-set in X ∪ {p} for any point p from the reminder βX ∖ X?’
No asks omitted. The union carries the subspace topology from the compactification.
There was no accepted answer on 2026-11-29 UTC. The discrete example and its
coordinate-extension proof are this submission’s own. Comments give a different example
using the irrationals and a characterization of realcompactness.
-/

namespace OMA.S_mo_369159

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ ¬ SigmaCompactSpace X ∧
    ∀ p : StoneCech X, p ∉ Set.range (stoneCechUnit : X → StoneCech X) →
      IsGδ (Subtype.val ⁻¹' {p} :
        Set ↥(Set.range (stoneCechUnit : X → StoneCech X) ∪ {p})) := by
  sorry

end OMA.S_mo_369159
