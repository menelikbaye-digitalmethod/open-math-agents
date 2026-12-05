import Mathlib

/-!
# A048211: Asymptotic Growth Ratio of Series-Parallel Resistor Networks

Source: https://oeis.org/A048211
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

A048211(n) is the number of distinct equivalent resistances that can be formed from `n` unit
resistors using only series (`r₁ + r₂`) and parallel (`(r₁⁻¹ + r₂⁻¹)⁻¹`) combinations.

Conjecture: There exists a positive constant `K` such that `a(n) / a(n - 1) → K` as `n → ∞`.
-/

namespace OMA.S_oeis_a048211

/-- All series and parallel combinations of one resistance from `s₁` and one from `s₂`. -/
def combineRes (s₁ s₂ : Finset ℚ) : Finset ℚ :=
  (s₁.biUnion fun r₁ => s₂.image fun r₂ => r₁ + r₂) ∪
  (s₁.biUnion fun r₁ => s₂.image fun r₂ => (r₁⁻¹ + r₂⁻¹)⁻¹)

/-- The list `[R(1), R(2), ..., R(n)]` of sets of distinct resistances from `1, ..., n` unit
resistors. -/
def resSets : ℕ → List (Finset ℚ)
  | 0 => []
  | 1 => [{1}]
  | n + 2 =>
    let prev := resSets (n + 1)
    let next := (Finset.range (n + 1)).biUnion fun k =>
      combineRes (prev.getD k ∅) (prev.getD (n - k) ∅)
    prev ++ [next]

/-- Number of distinct resistances obtainable from `n` unit resistors (A048211). -/
def resCount (n : ℕ) : ℕ :=
  ((resSets n).getLastD ∅).card

theorem main :
    ∃ K : ℝ, 0 < K ∧
      Filter.Tendsto (fun n : ℕ => (resCount n : ℝ) / (resCount (n - 1) : ℝ))
        Filter.atTop (nhds K) := by
  sorry

end OMA.S_oeis_a048211
