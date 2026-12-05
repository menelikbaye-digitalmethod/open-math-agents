import Mathlib

/-! # Is Quine's Mathematical Logic "ML" consistent with Azcel's Extensionality?
Source: https://mathoverflow.net/questions/478470

The domain consists of classes, and the sets are the classes that occur as elements.
The transitive closure carries just the membership relation, as in the question.
-/

namespace OMA.S_mo_478470

variable {C : Type*}

def IsSet (mem : C → C → Prop) (x : C) : Prop := ∃ y, mem x y

def Closure (mem : C → C → Prop) (x : C) : C → Prop :=
  Relation.TransGen (fun a b => mem b a) x

def ClosureIso (mem : C → C → Prop) (x y : C) : Prop :=
  ∃ e : {z // Closure mem x z} ≃ {z // Closure mem y z},
    ∀ a b : {z // Closure mem x z}, mem a.val b.val ↔ mem (e a).val (e b).val

/-- No class-membership structure with the indicated instances of ML's set
comprehension satisfies the proposed extensionality axiom. -/
theorem main : ¬ ∃ (C : Type) (mem : C → C → Prop),
    (∃ u, IsSet mem u ∧ ∀ z, mem z u ↔ IsSet mem z) ∧
    (∃ o, IsSet mem o ∧ ∀ z, ¬ mem z o) ∧
    (∀ x, IsSet mem x → ∃ s, IsSet mem s ∧ ∀ z, mem z s ↔ z = x) ∧
    (∀ x y, IsSet mem x → IsSet mem y → ClosureIso mem x y → x = y) := by sorry

end OMA.S_mo_478470
