import Mathlib

/-! # Which cocompact subgroups contain a cocompact normal subgroup?
Source: https://mathoverflow.net/questions/140990

Cocompact means that the coset quotient is compact. The normal-core criterion
works even without local compactness or a cocompactness assumption on H.
Without a properness requirement every group itself is a normal cocompact
subgroup. The final clause gives a noncompact nonabelian discrete locally
compact example with a proper normal cocompact subgroup.
-/
namespace OMA.S_mo_140990
abbrev ExampleGroup := Equiv.Perm (Fin 3) × Multiplicative ℤ
instance (priority := 2000) exampleTopology : TopologicalSpace ExampleGroup := ⊥
instance exampleDiscrete : DiscreteTopology ExampleGroup := ⟨rfl⟩

theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H : Subgroup G),
      (∃ N : Subgroup G, N.Normal ∧ N ≤ H ∧ CompactSpace (G ⧸ N)) ↔
        CompactSpace (G ⧸ H.normalCore)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      ∃ N : Subgroup G, N.Normal ∧ CompactSpace (G ⧸ N)) ∧
    (LocallyCompactSpace ExampleGroup ∧ IsTopologicalGroup ExampleGroup ∧
      ¬ CompactSpace ExampleGroup ∧
      (∃ x y : ExampleGroup, x * y ≠ y * x) ∧
      ∃ N : Subgroup ExampleGroup, N.Normal ∧ N ≠ ⊤ ∧
        CompactSpace (ExampleGroup ⧸ N)) := by sorry
end OMA.S_mo_140990
