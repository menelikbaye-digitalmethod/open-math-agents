import Mathlib

/-! # A cocompact lattice criterion for two generators
https://mathoverflow.net/questions/222735

Compact-open subgroup version, applicable with the standard vertex stabilizer in PGL₂ over a nonarchimedean local field. -/
namespace OMA.S_mo_222735

theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (U : Subgroup G), IsOpen (U : Set G) → IsCompact (U : Set G) → ∀ a b : G,
    let H := Subgroup.closure ({a,b} : Set G)
    (DiscreteTopology H ∧ CompactSpace (G ⧸ H)) ↔
    ({h : H | (h : G) ∈ U}).Finite ∧
      ∃ s : Finset G, ∀ g : G, ∃ r ∈ s, ∃ u : U, ∃ h : H, g = u.val * r * h.val := by sorry

end OMA.S_mo_222735
