import Mathlib

/-!
# Minimality is stronger than separation

Source: https://math.stackexchange.com/questions/3566870
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

If every element has a set that remains in the family after that
element is erased, the family separates its elements. The displayed
four-set family is union-closed and separates its elements, but it
fails this erasure condition.
-/

namespace OMA.S_mse_3566870

def ground {U : Type*} [DecidableEq U] (F : Finset (Finset U)) : Finset U :=
  F.biUnion id

def minimal {U : Type*} [DecidableEq U] (F : Finset (Finset U)) : Prop :=
  ∀ x ∈ ground F, ∃ S ∈ F, x ∈ S ∧ S.erase x ∈ F

def separating {U : Type*} [DecidableEq U] (F : Finset (Finset U)) : Prop :=
  ∀ x ∈ ground F, ∀ y ∈ ground F, x ≠ y →
    ∃ S ∈ F, (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)

def sample : Finset (Finset (Fin 3)) := {∅, {0,1}, {1,2}, {0,1,2}}

theorem main :
    (∀ {U : Type} [DecidableEq U] (F : Finset (Finset U)), minimal F → separating F) ∧
      (∀ A ∈ sample, ∀ B ∈ sample, A ∪ B ∈ sample) ∧
      separating sample ∧ ¬ minimal sample := by
  sorry

end OMA.S_mse_3566870