import Mathlib
/-! # Again on the ℒ functor on Prof
https://mathoverflow.net/questions/262462

Test the proposed comparison in the cosmos of truth values on discrete enriched categories. A 2-cell is pointwise implication. The enriched natural transformation object into a representable is the meet of the component implications. The evaluation below uses the object order in the displayed mate (the identity is on the first index of K).
-/
namespace OMA.S_mo_262462
abbrev Rel (A B : Type) := A → B → Prop
def cmp {A B C : Type} (p : Rel A B) (q : Rel B C) : Rel A C := fun a c => ∃ b, p a b ∧ q b c
def L {A B : Type} (k : Rel A B) : Rel B A := fun b a => ∀ x, k x b → x = a
def Cell {A B : Type} (p q : Rel A B) := ∀ a b, p a b → q a b
theorem main :
 (¬ ∀ (A' A B : Type) (q : Rel A' A) (k : Rel A B), Cell (L k) (cmp (L (cmp q k)) q)) ∧
 (¬ ∀ (A' A B : Type) (q : Rel A' A) (k : Rel A B), Cell (cmp (L (cmp q k)) q) (L k)) ∧
 (∀ (B A : Type) (k : Rel B A), Cell (cmp k (L k)) Eq) := by sorry
end OMA.S_mo_262462
