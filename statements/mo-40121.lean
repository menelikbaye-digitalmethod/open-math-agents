import Mathlib

namespace OMA.S_mo_40121

/-- The elements of the nth von Neumann natural number, labelled by their
natural-number indices. The successor adjoins precisely its predecessor. -/
def elements : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert n (elements n)

theorem main : (∀ a b c : ℕ, a ∈ elements b → b ∈ elements c → a ∈ elements c) ∧
    (∀ a : ℕ, a ∉ elements a) ∧ (∀ a b : ℕ, a ∈ elements b → b ∉ elements a) := by sorry

end OMA.S_mo_40121
