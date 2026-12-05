import Mathlib

/-!
MathOverflow 269036. Spectral radius of an infinite substochastic upper triangular matrix.
https://mathoverflow.net/questions/269036
Credit: @marcusbuffett

Every survival probability occurs even with spectral radius fixed at one
on bounded sequences. For a nonnegative matrix the supremum of the row
sums of its nth power is its ℓ∞ operator norm. The last limit is the
Gelfand formula in these row sums.
-/
namespace OMA.S_mo_269036
open Filter Topology

noncomputable def survive (P : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n+1 => fun i ↦ ∑' j, P i j * survive P n j

theorem main : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∃ P : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ P i j) ∧ (∀ i j, j ≤ i → P i j = 0) ∧
      (∀ i, Summable (P i) ∧ ∑' j, P i j ≤ 1) ∧
      Tendsto (fun n ↦ survive P n 0) atTop (𝓝 s) ∧
      (∀ n, sSup (Set.range (survive P n)) = 1) ∧
      Tendsto (fun n ↦ (sSup (Set.range (survive P n))) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by sorry
end OMA.S_mo_269036
