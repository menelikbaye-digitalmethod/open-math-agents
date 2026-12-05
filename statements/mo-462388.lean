import Mathlib

/-!
# Metrisable profinite groups

Source: https://mathoverflow.net/questions/462388
Credit: @marcusbuffett
-/

namespace OMA.S_mo_462388

open scoped BigOperators

open TopologicalSpace

/-- A countable product of the finite discrete field is metrizable.
Indexing the product by binary sequences gives a separable, nonmetrizable
profinite group instead. -/
theorem main : ∀ (p : ℕ) (_ : Nat.Prime p),
    letI : TopologicalSpace (ZMod p) := ⊥
    MetrizableSpace (ℕ → ZMod p) ∧
    CompactSpace ((ℕ → Bool) → ZMod p) ∧
    TotallyDisconnectedSpace ((ℕ → Bool) → ZMod p) ∧
    SeparableSpace ((ℕ → Bool) → ZMod p) ∧
    ¬ MetrizableSpace ((ℕ → Bool) → ZMod p) := by
  sorry

end OMA.S_mo_462388
