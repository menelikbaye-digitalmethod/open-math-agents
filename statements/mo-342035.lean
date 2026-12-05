import Mathlib

/-! Source: https://mathoverflow.net/questions/342035 -/

namespace OMA.S_mo_342035

/-- A multiplication-table check needs only the identity and products with a logarithmic-size generating set, even for a map that is not bijective. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G] (H : Type*) [Group H] [Finite H],
    ∃ S : Finset G, S.card ≤ Nat.log 2 (Nat.card G) ∧
      ∀ f : G → H,
        ((∀ x y, f (x * y) = f x * f y) ↔
          f 1 = 1 ∧ ∀ x s, s ∈ S → f (x * s) = f x * f s) := by sorry

end OMA.S_mo_342035
