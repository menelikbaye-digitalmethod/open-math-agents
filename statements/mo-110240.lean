import Mathlib

namespace OMA.S_mo_110240

open Set MeasureTheory

def prefixMass (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, p k

def bin (p : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Ico (prefixMass p n) (prefixMass p (n+1))

theorem main : ∀ (p : ℕ → ℝ), (∀ n, 0 ≤ p n) → HasSum p 1 →
    (∀ u ∈ Ico (0 : ℝ) 1, ∃! n, u ∈ bin p n) ∧
    (∀ n, bin p n ⊆ Ico 0 1 ∧ volume (bin p n) = ENNReal.ofReal (p n)) := by
  sorry

end OMA.S_mo_110240
