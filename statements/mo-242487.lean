import Mathlib

/-! # Circular reasoning in proof of bounded comprehension
https://mathoverflow.net/questions/242487

Write the Σ₁ predicate in witness form, with `R` the decidable matrix (including
any oracle parameters). Finite sets are exhibited as duplicate-free finite
lists. In the infinite alternative require a decidable existential definition
of the graph as well as totality; a total single-valued Σ₁ graph is Δ₁.
-/
namespace OMA.S_mo_242487

theorem main : ∀ R : ℕ → ℕ → Bool,
    (∃ l : List ℕ, l.Nodup ∧ ∀ i, i ∈ l ↔ ∃ w, R i w = true) ∨
    (∃ f : ℕ → ℕ, Function.Injective f ∧
      (∀ i, (∃ w, R i w = true) ↔ ∃ m, f m = i) ∧
      ∃ D : ℕ → ℕ → ℕ → Bool, ∀ m i, f m = i ↔ ∃ t, D m i t = true) := by sorry

end OMA.S_mo_242487
