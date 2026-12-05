import Mathlib

namespace OMA.S_mo_498659

private def segmentCount (k : ℕ) : ℕ := (3 ^ k - 1) / 2

/-- MathOverflow 498659 (https://mathoverflow.net/questions/498659/).
A polygonal path of the optimal segment count covering the three-point
grid in positive dimension must start outside the open cube. Consecutive
vertices are the ends of a segment and may lie anywhere in the space. -/
theorem main :
    ∀ (k : ℕ), 0 < k →
      ∀ p : Fin (segmentCount k + 1) → (Fin k → ℝ),
        (∀ j : Fin (segmentCount k), p j.castSucc ≠ p j.succ) →
        (∀ x : Fin k → ℝ, (∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2) →
          ∃ j : Fin (segmentCount k), x ∈ segment ℝ (p j.castSucc) (p j.succ)) →
        ¬ (∀ i, 0 < p 0 i ∧ p 0 i < 2) := by
  sorry

end OMA.S_mo_498659
