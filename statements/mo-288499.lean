import Mathlib

/-! # Paths in Cech closure spaces
https://mathoverflow.net/questions/288499

Even the endpoint-existence consequences of the two proposed specializations are incompatible.
-/
namespace OMA.S_mo_288499
open Set

structure Cech (X : Type) where
  cl : Set X → Set X
  empty : cl ∅ = ∅
  extensive : ∀ s, s ⊆ cl s
  union_eq : ∀ s t, cl (s ∪ t) = cl s ∪ cl t

noncomputable def ofTop (X : Type) [TopologicalSpace X] : Cech X :=
  ⟨closure, closure_empty, fun _ => subset_closure, fun s t => closure_union⟩

def ofRel {X : Type} (R : X → X → Prop) (h : ∀ x, R x x) : Cech X where
  cl s := {y | ∃ x ∈ s, R x y}
  empty := by ext; simp
  extensive := fun _ x hx => ⟨x, hx, h x⟩
  union_eq := by intros; ext; simp only [mem_setOf_eq, mem_union]; aesop

theorem main : ¬ ∃ P : (X : Type) → Cech X → X → X → Prop,
    (∀ (X : Type) (T : TopologicalSpace X) (x y : X),
      P X (@ofTop X T) x y ↔ Nonempty (@Path X T x y)) ∧
    (∀ (X : Type) (R : X → X → Prop) (h : ∀ x, R x x) (x y : X),
      P X (ofRel R h) x y ↔ Relation.ReflTransGen R x y) := by sorry
end OMA.S_mo_288499
