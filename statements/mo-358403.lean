import Mathlib

/-! Source: https://mathoverflow.net/questions/358403 -/

namespace OMA.S_mo_358403

open Set Filter Topology

/-- Continuity into a weaker topology lifts when the function locally takes values in compact subsets of the stronger topology. -/
theorem main : ∀ {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace G] [T2Space G] (i : F → G), Continuous i → Function.Injective i →
  ∀ f : E → F, Continuous (i ∘ f) →
    (∀ x, ∃ K : Set F, IsCompact K ∧ ∀ᶠ y in 𝓝 x, f y ∈ K) → Continuous f := by sorry

end OMA.S_mo_358403
