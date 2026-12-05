import Mathlib
/-! # A Whitehead theorem for 3-categories
https://mathoverflow.net/questions/358571

Test the proposed strict-functor criterion on one-object strict 3-categories:
1-cells form an abelian group (composition is addition), with a unique
2-cell x ⇒ y iff x-y belongs to a chosen subgroup, and only identity
3-cells. Subgroup closure makes both compositions of 2-cells well-defined.
All cells are invertible. Strict 3-functors are exactly the additive maps
preserving the 2-cell relation. Essential surjectivity is automatic.
-/
namespace OMA.S_mo_358571
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
def Cell (H : AddSubgroup A) (x y : A) : Prop := x-y ∈ H
/-- A strict functor on the unique hom 2-category is just a function
preserving the thin 2-cell relation. Its inverse up to natural equivalence
need not preserve addition (horizontal composition in the ambient category). -/
def LocalEq (H : AddSubgroup A) (K : AddSubgroup B) (f : A →+ B) : Prop :=
  ∃ g : B → A, (∀ x y, Cell K x y → Cell H (g x) (g y)) ∧
    (∀ x, Cell H (g (f x)) x) ∧ (∀ y, Cell K y (f (g y)))
/-- An equivalence transformation has an invertible component u at the
single object and invertible naturality squares. Coherences follow from
thinness; the inverse uses -u. -/
def NatEq (H : AddSubgroup A) (p q : A → A) : Prop :=
  ∃ u : A, ∀ x, Cell H (u + p x) (q x + u)
def GlobalEq (H : AddSubgroup A) (K : AddSubgroup B) (f : A →+ B) : Prop :=
  ∃ g : B →+ A, (∀ x y, Cell K x y → Cell H (g x) (g y)) ∧
    NatEq H (fun x => g (f x)) id ∧ NatEq K id (fun y => f (g y))
/-- The proposed criterion restricted to this family (a necessary special
case of the general assertion). -/
theorem main : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup A) (K : AddSubgroup B) (f : A →+ B),
    (∀ x y, Cell H x y → Cell K (f x) (f y)) → (GlobalEq H K f ↔ LocalEq H K f) := by sorry
end OMA.S_mo_358571
