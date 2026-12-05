import Mathlib

/-! # Is it consistent to have these kinds of acyclic hereditarily size sets?
https://mathoverflow.net/questions/463778

Here `r` denotes membership, and the set construction in the second hypothesis
is deletion of one element followed by adjunction of one element (Separation,
Pairing and Union). The obstruction applies to every size at least two. -/

namespace OMA.S_mo_463778

universe u

/-- Membership in `Tc(y)` is a nonempty membership path ending at `y`. -/
def below {V : Type u} (r : V → V → Prop) := Relation.TransGen r

/-- Membership in `Tc({y})` allows the empty path as well. Cardinalities are
compared up to bijection, independently of their Scott representatives. -/
def hereditary {V : Type u} (r : V → V → Prop) (κ : Cardinal.{u}) (y : V) : Prop :=
  ∀ z, Relation.ReflTransGen r z y → Cardinal.mk {w : V // r w z} = κ

theorem main : ∀ {V : Type u} (r : V → V → Prop) (κ : Cardinal.{u}),
    (∀ x, ¬ below r x x) →
    (∀ y a b : V, ∃ x : V, ∀ z : V, r z x ↔ (r z y ∧ z ≠ a) ∨ z = b) →
    2 ≤ κ →
    (∃ y, hereditary r κ y) →
    (∀ x y, hereditary r κ x → hereditary r κ y → x ≠ y →
      below r x y ∨ below r y x) →
    False := by sorry

end OMA.S_mo_463778
