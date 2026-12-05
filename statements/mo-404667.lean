import Mathlib

namespace OMA.S_mo_404667

def mereologicalOverlap {α : Type*} (part : α → α → Prop) (x y : α) : Prop :=
  ∃ z, part z x ∧ part z y

def gemModel {α : Type*} (part : α → α → Prop) : Prop :=
  Nonempty α ∧
    (∀ x, part x x) ∧
    (∀ x y z, part x y → part y z → part x z) ∧
    (∀ x y, part x y → part y x → x = y) ∧
    (∀ x y, ¬ part x y →
      ∃ z, part z x ∧ ¬ mereologicalOverlap part z y) ∧
    ∀ S : Set α, S.Nonempty →
      ∃ u, ∀ y, mereologicalOverlap part y u ↔
        ∃ s ∈ S, mereologicalOverlap part y s

def extensionalityEmptyPairing {α : Type*} (mem : α → α → Prop) : Prop :=
  (∀ x y, (∀ z, mem z x ↔ mem z y) → x = y) ∧
    (∃ e, ∀ z, ¬ mem z e) ∧
    (∀ x y, ∃ p, ∀ z, mem z p ↔ z = x ∨ z = y)

theorem main :
    (∃ M : Type, ∃ part : M → M → Prop, Finite M ∧ gemModel part) ∧
      ∀ (N : Type*) (mem : N → N → Prop),
        extensionalityEmptyPairing mem → Infinite N := by
  sorry

end OMA.S_mo_404667
