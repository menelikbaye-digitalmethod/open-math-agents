import Mathlib

/-! Source: https://mathoverflow.net/questions/171722 -/

namespace OMA.S_mo_171722

open MulAction

/-- Orbit–stabilizer for a continuous action of a compact group on a
Hausdorff space. For a compact acting monoid, the orbit identifies with the
quotient by equality of the images of the chosen point. This includes
continuous monoid actions on Hausdorff topological vector spaces. -/
theorem main :
    (∀ (G X : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X),
      ∃ e : (G ⧸ stabilizer G x) ≃ₜ orbit G x,
        ∀ g : G, (e (QuotientGroup.mk g) : X) = g • x) ∧
    (∀ (M X : Type) [Monoid M] [TopologicalSpace M] [CompactSpace M]
      [TopologicalSpace X] [T2Space X] [MulAction M X] [ContinuousSMul M X] (x : X),
      ∃ e : Quotient (Setoid.ker (fun m : M => m • x)) ≃ₜ Set.range (fun m : M => m • x),
        ∀ m : M, (e (@Quotient.mk' M (Setoid.ker (fun m : M => m • x)) m) : X) = m • x) := by sorry

end OMA.S_mo_171722
