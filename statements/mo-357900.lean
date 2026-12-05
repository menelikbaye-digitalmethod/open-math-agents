import Mathlib

/-!
# Is there a method to find the order of a lift of an element of order 2 to the Schur cover?

Source: https://mathoverflow.net/questions/357900

In a Schur cover, square any chosen lift of the involution and compute
in the central kernel. The order of each lift is twice the order of
its square. From a single lift x, the full set of possible orders is
obtained by multiplying x² by the squares of all kernel elements.
-/

namespace OMA.S_mo_357900

theorem main : ∀ {H G : Type*} [Group H] [Finite H] [Group G]
    (π : H →* G), Function.Surjective π → π.ker ≤ Subgroup.center H →
    ∀ (g : G), orderOf g = 2 → ∀ (x : H), π x = g →
      x ^ 2 ∈ π.ker ∧
      orderOf x = 2 * orderOf (x ^ 2) ∧
      {n : ℕ | ∃ y : H, π y = g ∧ orderOf y = n} =
        {n : ℕ | ∃ k : π.ker, 2 * orderOf (x ^ 2 * (k : H) ^ 2) = n} := by
  sorry

end OMA.S_mo_357900
