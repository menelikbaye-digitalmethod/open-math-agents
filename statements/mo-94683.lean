import Mathlib

/-!
# Groups with decomposable automorphism group

Source: https://mathoverflow.net/questions/94683
Credit: @bry789123-star

The post recalls one general fact as well known: if H and K are finite groups of coprime
order, then Aut(H x K) = Aut(H) x Aut(K). That fact is what is stated here, as the existence
of a group isomorphism between the automorphism group of the direct product and the direct
product of the automorphism groups. The post's wider question, what is known in general about
finite groups whose automorphism group is decomposable, is not what is stated.
-/

namespace OMA.S_mo_94683

theorem main : ∀ (H K : Type) [Group H] [Group K] [Finite H] [Finite K],
    (Nat.card H).Coprime (Nat.card K) →
    Nonempty (MulAut (H × K) ≃* MulAut H × MulAut K) := by
  sorry

end OMA.S_mo_94683
