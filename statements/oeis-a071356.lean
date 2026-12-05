import Mathlib

/-!
# A071356: Inversion sequences avoiding e(i) > e(j) <= e(k)

Source: https://oeis.org/A071356
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A071356: Expansion of (1 - 2*x - sqrt(1 - 4*x - 4*x^2))/(4*x^2).

Statement:
Conjecturally, the number of sequences (e(1), ..., e(n+1)), 0 <= e(i) < i, such that there is
no triple i < j < k with e(i) > e(j) <= e(k). [Martinez and Savage, 2.19]

Conventions:
- The generating function `A(x) = (1 - 2x - sqrt(1 - 4x - 4x^2)) / (4x^2)` is characterized
  in `PowerSeries ℚ` by `2 * X^2 * A^2 - (1 - 2 * X) * A + 1 = 0`.
-/

namespace OMA.S_oeis_a071356

/-- Number of inversion sequences of length `n + 1` avoiding `e(i) > e(j) <= e(k)` for `i < j < k`. -/
noncomputable def invSeqCount (n : ℕ) : ℕ :=
  {e : Fin (n + 1) → ℕ | (∀ i : Fin (n + 1), e i ≤ i.val) ∧
    ∀ i j k : Fin (n + 1), i < j → j < k → ¬ (e i > e j ∧ e j ≤ e k)}.ncard

/-- Ordinary generating function `Sum_{n >= 0} invSeqCount n * X^n`. -/
noncomputable def A : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (invSeqCount n : ℚ))

theorem main :
    2 * PowerSeries.X ^ 2 * A ^ 2 - (1 - 2 * PowerSeries.X) * A + 1 = 0 := by
  sorry

end OMA.S_oeis_a071356
