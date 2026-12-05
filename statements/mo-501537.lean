import Mathlib

/-!
# MathOverflow mo-501537: number of subgroups of finite non-abelian simple groups

Source: https://mathoverflow.net/questions/501537
-- Credit: @max-otc

The question asks whether two non-isomorphic non-abelian finite simple groups can have exactly
the same number of subgroups (they may have different orders). The asker believes not. The
statement below is this belief: if two non-abelian finite simple groups have the same number
of subgroups, they are isomorphic.

Conventions: the number of subgroups of `G` is `Nat.card (Subgroup G)`, which is finite for
finite `G`. A group is non-abelian when it is not commutative. Isomorphism is `G ≃* H`.
-/

namespace OMA.S_mo_501537

/-- The number of subgroups of a group `G`. -/
noncomputable def numSubgroups (G : Type) [Group G] : ℕ := Nat.card (Subgroup G)

theorem main :
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
      [IsSimpleGroup G] [IsSimpleGroup H],
      (¬ ∀ a b : G, a * b = b * a) →
      (¬ ∀ a b : H, a * b = b * a) →
      numSubgroups G = numSubgroups H →
      Nonempty (G ≃* H) := by
  sorry

end OMA.S_mo_501537
