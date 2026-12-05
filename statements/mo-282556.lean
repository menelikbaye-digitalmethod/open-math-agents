import Mathlib
/-! # Representations of the intersections of two algebraic subgroups
https://mathoverflow.net/questions/282556

Test the proposed object description on one-dimensional representations of finite constant groups. A zigzag starting in dimension one cannot leave that dimension. For characters isomorphism is equality. -/
namespace OMA.S_mo_282556
abbrev Char (G : Type) [Group G] := G →* Multiplicative (ZMod 2)
def Edge {G H K : Type} [Group G] [Group H] [Group K] (i : H →* G) (j : K →* G) (a b : Sum (Char H) (Char K)) : Prop :=
  ∃ c : Char G, a = .inl (c.comp i) ∧ b = .inr (c.comp j)
theorem main : ∀ (G H K : Type) [Group G] [Group H] [Group K] [Finite G] [Finite H] [Finite K] (i : H →* G) (j : K →* G), Function.Injective i → Function.Injective j → ∀ (a : Char H) (b : Char K), (∀ h k, i h = j k → a h = b k) → Relation.EqvGen (Edge i j) (.inl a) (.inr b) := by sorry
end OMA.S_mo_282556
