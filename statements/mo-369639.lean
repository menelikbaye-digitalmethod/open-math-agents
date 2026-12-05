import Mathlib

namespace OMA.S_mo_369639

def proper {v b : ℕ} {α : Type*} (B : Fin b → Finset (Fin v)) (c : Fin b → α) : Prop :=
  ∀ i j, i ≠ j → (B i ∩ B j).Nonempty → c i ≠ c j

def listColorable {v b : ℕ} (B : Fin b → Finset (Fin v)) (k : ℕ) : Prop :=
  ∀ L : Fin b → Finset ℕ, (∀ i, (L i).card = k) →
    ∃ c : Fin b → ℕ, (∀ i, c i ∈ L i) ∧ proper B c

def resolves {v b r : ℕ} (B : Fin b → Finset (Fin v)) (c : Fin b → Fin r) : Prop :=
  ∀ p color, ∃! i, p ∈ B i ∧ c i = color

theorem main : ∀ (v b : ℕ) (B : Fin b → Finset (Fin v)), 0 < v →
    (∀ i, (B i).card = 3) →
    (∀ p q : Fin v, p ≠ q → ∃! i, p ∈ B i ∧ q ∈ B i) →
    let r := (v - 1) / 2
    listColorable B (3 * (r - 1) + 1) ∧
    (∀ k, ((∃ c : Fin b → Fin k, proper B c) ∨ listColorable B k) → r ≤ k) ∧
    ((∃ c : Fin b → Fin r, proper B c) ↔ ∃ c : Fin b → Fin r, resolves B c) := by sorry

end OMA.S_mo_369639
