import Mathlib

/-!
# A scheduled randomized switch has discontinuous transition probabilities
Source: https://mathoverflow.net/questions/318806

A two-state device keeps its current setting except at time 1, when it
draws a fresh fair bit (for example, a randomized assignment at a scheduled
trial). The transition probabilities are the identity matrix if an
interval misses the reset and have every entry 1/2 if it crosses the reset.
The rows are probability distributions and the transition functions obey
the Chapman–Kolmogorov identity.
-/

namespace OMA.S_mo_318806

theorem main :
    ∃ P : ℝ → ℝ → Bool → Bool → ℝ,
      (∀ s t, s ≤ t → ∀ i j, 0 ≤ P s t i j) ∧
      (∀ s t, s ≤ t → ∀ i, ∑ j : Bool, P s t i j = 1) ∧
      (∀ t i j, P t t i j = if i = j then 1 else 0) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ i j,
        P s t i j = ∑ k : Bool, P s u i k * P u t k j) ∧
      ¬ ContinuousAt (fun t => P 0 t false true) 1 := by
  sorry

end OMA.S_mo_318806
