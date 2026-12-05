import Mathlib

/-!
# On a shifted sum involving omega function

Source: https://mathoverflow.net/questions/488750
Credit: @marcusbuffett
-/

namespace OMA.S_mo_488750

open scoped BigOperators

open Finset

theorem main : ∀ x : ℝ, 2 ≤ x →
    let N := ⌊x⌋₊ + 2
    (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
      (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p) ≤
      Real.sqrt N * Real.log x * N * (1 + Real.log N) := by
  sorry

end OMA.S_mo_488750
