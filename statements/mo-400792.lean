import Mathlib

/-!
# MathOverflow 400792: Classifying normal closures of a group

Source: https://mathoverflow.net/questions/400792
Credit: @YevhenDiachenko0

For a group `G`, a normal closure of `G` is a group `N ⊇ G` that is the normal closure of `G` in
itself. The precise questions of the post are: is it ever the case that there is only a set of
possible normal closures `N ⊇ G` up to isomorphism, and is it ever the case that there is a
proper class of nonisomorphic ones? `main` is the conjunction of the two (the other bullets of the
post are open-ended). Conventions: `G ⊆ N` is an injective homomorphism `f : G →* N` with
`Subgroup.normalClosure (Set.range f) = ⊤`; everything lives in one universe `u`; only a set up
to isomorphism is rendered as: the cardinalities of the possible `N` are bounded by a cardinal,
and a proper class as: they are unbounded (groups of bounded cardinality form a set of
isomorphism classes, and groups of different cardinalities are not isomorphic).
-/

namespace OMA.S_mo_400792

universe u

theorem main :
    (∃ (G : Type u) (_ : Group G), ∃ κ : Cardinal.{u},
      ∀ (N : Type u) (_ : Group N) (f : G →* N), Function.Injective f →
        Subgroup.normalClosure (Set.range f) = ⊤ → Cardinal.mk N ≤ κ) ∧
    (∃ (G : Type u) (_ : Group G), ∀ κ : Cardinal.{u},
      ∃ (N : Type u) (_ : Group N) (f : G →* N), Function.Injective f ∧
        Subgroup.normalClosure (Set.range f) = ⊤ ∧ κ ≤ Cardinal.mk N) := by
  sorry

end OMA.S_mo_400792
