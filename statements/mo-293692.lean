import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# Elements of a group than can achieve all orders in its quotients

Source: https://mathoverflow.net/questions/293692 (Bruno Martelli, 23 February 2018).
Credit: @yhay81

The question calls an element `g` of a group `G` nice if `g` has infinite order and, for every
`k > 0`, the image of `g` in `G / N(g^k)` has order exactly `k`, where `N(g^k)` is the normal
closure of `g^k`. Its edit records the equivalence pointed out in the comments (and proved
there in a short comment): `g` is nice if and only if every positive integer is the order of
the image of `g` in some quotient of `G`. That equivalence is stated here. A quotient of `G` is
given as `G ⧸ N` for a normal subgroup `N`; every quotient of `G` is isomorphic to one of these,
and the order of the image of `g` does not change under isomorphism. Infinite order is
`orderOf g = 0` in Mathlib.

Not stated here: the question's requests for standard terminology and for groups where nice
elements exist, and the other remarks in the comments.
-/

namespace OMA.S_mo_293692

theorem main :
    ∀ {G : Type} [Group G] (g : G),
      (orderOf g = 0 ∧
          ∀ k : ℕ, 0 < k →
            orderOf (QuotientGroup.mk g : G ⧸ Subgroup.normalClosure {g ^ k}) = k) ↔
        ∀ k : ℕ, 0 < k → ∃ N : Subgroup G, ∃ _ : N.Normal,
          orderOf (QuotientGroup.mk g : G ⧸ N) = k := by
  sorry

end OMA.S_mo_293692
