import Mathlib

/-!
# Pushforward of covering maps

Source: https://mathoverflow.net/questions/342792
Credit: @harryxo

The source defines pushforward through left Kan extension of the monodromy action.
It asks how to compute it and in particular asks what happens to the connected
`n`-fold circle cover along the `k`-fold circle cover.

Formalization notes:
* A transitive monodromy action of `G` with stabilizer `K` is the left action on
  cosets `G ⧸ K`. An arbitrary monodromy action splits as a disjoint union of
  transitive actions, and the left Kan extension preserves that union.
* `IsOrbitPushforward` specifies the universal property of that left Kan
  extension. The unit sends the coset of `a` to the coset of `f a`. The
  condition on representatives is equivalent to agreement along the unit.
* For the circle the monodromy group is `Multiplicative ℤ`, and `period n`
  is the subgroup of multiples of `n`. The `k`-fold cover induces
  multiplication by `k` on the fundamental group.
* `main` computes the transitive pushforward via the image of the stabilizer
  and gives the connected `k * n`-fold cover in the circle example. For the
  map from a point, the trivial stabilizer gives the regular action of ℤ.
-/

namespace OMA.S_mo_342792

def IsOrbitPushforward {G H : Type*} [Group G] [Group H] (f : G →* H)
    (K : Subgroup G) (L : Subgroup H) : Prop :=
  K.map f ≤ L ∧
    ∀ (Y : Type*) [MulAction H Y] (u : G ⧸ K → Y),
      (∀ (g : G) (x : G ⧸ K), u (g • x) = f g • u x) →
      ∃! v : H ⧸ L → Y,
        (∀ (h : H) (x : H ⧸ L), v (h • x) = h • v x) ∧
          ∀ a : G, v (QuotientGroup.mk (f a)) = u (QuotientGroup.mk a)

def period (n : ℕ) : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))

def circleMap (k : ℕ) : Multiplicative ℤ →* Multiplicative ℤ :=
  zpowersHom _ (Multiplicative.ofAdd (k : ℤ))

theorem main :
    (∀ {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G),
      IsOrbitPushforward f K (K.map f)) ∧
    (∀ n k : ℕ, 0 < n → 0 < k →
      IsOrbitPushforward (circleMap k) (period n) (period (k * n))) := by
  sorry

end OMA.S_mo_342792
