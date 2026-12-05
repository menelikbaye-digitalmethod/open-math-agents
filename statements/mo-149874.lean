import Mathlib

/-! # “Definitive” Noncommutative Space
https://mathoverflow.net/questions/149874

A necessary condition for a space to be an orbit space of a locally compact
Hausdorff group-space is that every closed subspace be Baire.
-/
namespace OMA.S_mo_149874

theorem main : ∀ {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y],
    (Quotient (MulAction.orbitRel G X) ≃ₜ Y) → ∀ (F : Set Y), IsClosed F →
    BaireSpace F := by sorry

end OMA.S_mo_149874
