import Mathlib

/-! # Relation of nerve of groupoid and 1st Postnikov object
https://mathoverflow.net/questions/308007

We test the assertion on nerves of groupoids H: these are Kan 1-types,
so B itself is a first Postnikov object and its based groups are Aut_H.
A weak equivalence has to induce a bijection on edge components.
-/
namespace OMA.S_mo_308007
open CategoryTheory Simplicial

abbrev V (X : SSet) := X _⦋0⦌
def EdgeRel (X : SSet) (a b : V X) : Prop := ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b

def OnComponentsBijective {X Y : SSet} (f : X ⟶ Y) : Prop :=
  (∀ a b : V X, Relation.EqvGen (EdgeRel Y) (f.app _ a) (f.app _ b) → Relation.EqvGen (EdgeRel X) a b) ∧
  (∀ y : V Y, ∃ x : V X, Relation.EqvGen (EdgeRel Y) (f.app _ x) y)

abbrev N (A : Type) (h : Groupoid.{0} A) := @nerve A h.toCategory
abbrev Loops (A : Type) (h : Groupoid.{0} A) (a : A) := @Aut A h.toCategory a

theorem main : ∃ (A : Type) (_ : Nontrivial A) (H G : Groupoid.{0} A),
    (∀ a, Nonempty (Loops A H a ≃* Loops A G a)) ∧
    (∀ f : N A H ⟶ N A G, ¬ OnComponentsBijective f) ∧
    (∀ f : N A G ⟶ N A H, ¬ OnComponentsBijective f) := by sorry
end OMA.S_mo_308007
