import Mathlib

/-!
# Alternate way to group complete a homotopy commutative topological monoid

Source: https://mathoverflow.net/questions/451884
Credit: @bry789123-star

The post states, as background, that the group completion of a discrete commutative
monoid `N` is `(N × N) / N`, the quotient of `N × N` by the diagonal action of `N`,
and that the completion map sends `n` to the class of `(1, n)`. Stated here: the
componentwise product descends to a commutative group structure on this quotient,
and `n ↦ [(1, n)]` has the universal property of the group completion (every monoid
hom from `N` to a commutative group factors uniquely through it). The post's actual
questions (about homotopy quotients of topological monoids) are not stated here.
-/

namespace OMA.S_mo_451884

/-- The orbit relation of the diagonal action of `N` on `N × N`:
`p` is related to `p * (n, n)`. The quotient `Quot (diagRel N)` is `(N × N) / N`. -/
def diagRel (N : Type) [CommMonoid N] (p q : N × N) : Prop :=
  ∃ n : N, q = (p.1 * n, p.2 * n)

theorem main : ∀ (N : Type) [CommMonoid N],
    ∃ inst : CommGroup (Quot (diagRel N)),
      letI := inst
      (∀ p q : N × N, Quot.mk (diagRel N) p * Quot.mk (diagRel N) q =
          Quot.mk (diagRel N) (p * q)) ∧
      ∀ (G : Type) [CommGroup G] (f : N →* G),
        ∃! g : Quot (diagRel N) →* G, ∀ n : N, g (Quot.mk (diagRel N) (1, n)) = f n := by
  sorry

end OMA.S_mo_451884
