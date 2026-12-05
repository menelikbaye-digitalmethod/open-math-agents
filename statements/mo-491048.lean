import Mathlib
/-! # Can we always extend these finitely axiomatized first order theories with stages?
https://mathoverflow.net/questions/491048

We give a counterexample. First-order formulas below are written in their relational semantics (`r` interprets membership, Lean equality interprets equality). The three displayed comprehension predicates have respectively one, one and zero parameters. We show the stronger obstruction that even the empty initial stage alone cannot be added, and the stronger successor property for every object, not just naturals.
-/
namespace OMA.S_mo_491048

def Ext {D : Type} (r : D → D → Prop) := ∀ a b, (∀ y, r y a ↔ r y b) → a = b

def Sing {D : Type} (r : D → D → Prop) := ∀ x, ∃ s, ∀ y, r y s ↔ y = x

def SuccAx {D : Type} (r : D → D → Prop) := ∀ x, ∃ s, ∀ y, r y s ↔ r y x ∨ y = x

def EmptyObj {D : Type} (r : D → D → Prop) := ∃ e, ∀ z, ¬ r z e

def GuardAx {D : Type} (r : D → D → Prop) := ∃ s, ∀ y, r y s ↔ (EmptyObj r → ¬ r y y)

def T {D : Type} (r : D → D → Prop) := Ext r ∧ Sing r ∧ SuccAx r ∧ GuardAx r

theorem main : (∃ (D : Type) (_ : Nonempty D) (r : D → D → Prop), T r) ∧
  (∀ (D : Type) (r : D → D → Prop), T r → (∀ x, ∃ y, r x y) ∧ SuccAx r) ∧
  (∀ (D : Type) (r : D → D → Prop), T r → ¬ EmptyObj r) := by sorry
end OMA.S_mo_491048
