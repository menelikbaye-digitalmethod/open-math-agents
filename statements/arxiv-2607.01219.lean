import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.S_arxiv_2607_01219

/-- Proposition 2 with Betti numbers b, lower support bound L, and even
eventual period Δ starting at P. The rational χ is the mean Euler
characteristic computed by the period average in the proof. -/
theorem main :
    ∀ (b : ℤ → ℕ) (L P Δ p : ℤ), L ≤ P → 0 < Δ → Even Δ → 0 ≤ p →
    (∀ m < L, b m = 0) → (∀ m ≥ P, b (m + Δ) = b m) →
    ∀ j ≥ P,
    let w := fun m : ℤ => (-1 : ℚ) ^ m * (b m : ℚ)
    let χ := (∑ m ∈ Finset.Ico P (P + Δ), w m) / (Δ : ℚ)
    let f := fun k : ℤ => (k : ℚ) * χ - ∑ m ∈ Finset.Ico L (k + p + 1), w m
    f j = f (j + Δ) := by
  sorry

end OMA.S_arxiv_2607_01219
