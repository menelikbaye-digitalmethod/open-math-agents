import Mathlib
/-! # Doubts on a paper by Lang in Transcendental Number Theory
Source: https://mathoverflow.net/questions/254730 -/
namespace OMA.S_mo_254730
/-- Maximum vanishing boxes, their dependence on an initial threshold, and the distinction between absolute and one-sided logarithmic estimates. -/
theorem main :
    (∀ (d : ℕ) (z : Fin d → ℂ) (F : ℂ → ℂ) (S : ℕ),
      0 < S →
      (∀ k : Fin d → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ S) → F (∑ i, (k i : ℂ) * z i) = 0) →
      (∃ k : Fin d → ℕ, (∀ i, 1 ≤ k i) ∧ F (∑ i, (k i : ℂ) * z i) ≠ 0) →
      ∃ s : ℕ, S ≤ s ∧
        (∀ k : Fin d → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ s) → F (∑ i, (k i : ℂ) * z i) = 0) ∧
        (∀ t : ℕ, (∀ k : Fin d → ℕ, (∀ i, 1 ≤ k i ∧ k i ≤ t) → F (∑ i, (k i : ℂ) * z i) = 0) → t ≤ s)) ∧
    (∀ a : ℕ → ℝ, (∀ s : ℕ, s ≥ 1 → 0 < a s) →
      (∃ A : ℝ, ∀ s : ℕ, s ≥ 1 → |Real.log (a s)| ≤ A * (s : ℝ) ^ (5 / 2 : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, s ≥ 1 → C ^ (-((s : ℝ) ^ (5 / 2 : ℝ))) ≤ a s) ∧
    (∃ a : ℕ → ℝ, (∀ s : ℕ, s ≥ 1 → 0 < a s) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ s : ℕ, s ≥ 1 → Real.log (a s) ≤ A * (s : ℝ) ^ (5 / 2 : ℝ)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, s ≥ 1 → C ^ (-((s : ℝ) ^ (5 / 2 : ℝ))) ≤ a s) := by
  sorry
end OMA.S_mo_254730
