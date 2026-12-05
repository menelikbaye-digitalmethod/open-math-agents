import Mathlib

/-!
# Do infinitely many Leinster groups give infinitely many perfect numbers?

Source: https://mathoverflow.net/questions/297243
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question. A Leinster group is a finite group whose order equals the sum of the orders of its
proper normal subgroups, i.e. the sum of the orders of all its normal subgroups is twice its order. By
Leinster's theorem, an abelian group is a Leinster group if and only if it is cyclic of perfect order,
so infinitely many perfect numbers give infinitely many Leinster groups. The question asks for the
converse: do infinitely many Leinster groups imply infinitely many (abelian Leinster groups, that is)
perfect numbers? A comment says this is probably open.

Conventions.
* Leinster group: a finite group `G` with `∑ |N| = 2 |G|`, the sum over all normal subgroups `N`.
* Infinitely many Leinster groups (up to isomorphism) is stated as: the set of orders of Leinster
  groups is infinite. This is equivalent, since there are only finitely many groups of a given order
  up to isomorphism.
* Perfect numbers are Mathlib's `Nat.Perfect`.
-/

namespace OMA.S_mo_297243

/-- A finite group is a Leinster group if the orders of its normal subgroups sum to twice its
order. -/
def IsLeinster (G : Type) [Group G] [Finite G] : Prop :=
  ∑ᶠ N : {N : Subgroup G // N.Normal}, Nat.card N.1 = 2 * Nat.card G

/-- The orders of Leinster groups. -/
def leinsterOrders : Set ℕ :=
  {n | ∃ (G : Type) (_ : Group G) (_ : Finite G), IsLeinster G ∧ Nat.card G = n}

/-- If there are infinitely many Leinster groups, then there are infinitely many perfect numbers. -/
theorem main : leinsterOrders.Infinite → {n : ℕ | n.Perfect}.Infinite := by
  sorry

end OMA.S_mo_297243
