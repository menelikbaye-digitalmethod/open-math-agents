import Mathlib

/-!
# Infinite non-commutative groups all of whose proper subgroups are commutative

Source: https://mathoverflow.net/questions/296422
-- Credit: @max-otc

Question (mo-296422): Is there an infinite non-commutative group `G` such that every proper
subgroup of `G` is commutative?

Conventions: the claim is the existence of a group `G` (in `Type`) that is infinite,
not commutative, and such that every subgroup `H ≠ ⊤` is commutative.
-/

namespace OMA.S_mo_296422

theorem main :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ (¬ ∀ a b : G, a * b = b * a) ∧
      ∀ H : Subgroup G, H ≠ ⊤ → ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
  sorry

end OMA.S_mo_296422
