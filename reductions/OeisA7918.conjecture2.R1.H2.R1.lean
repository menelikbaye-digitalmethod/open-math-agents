import OMAReductions.R_OeisA7918_conjecture2_R1
import Mathlib
/-!
# A7918 conjecture 2, step `OeisA7918.conjecture2.R1.H2`: split at `p = 3000`
* `H1`: `p ≤ 3000`: the next prime is an explicit witness; `log p > 0.6931471803·k` for `2^k ≤ p`.
* `H2`: `3000 < p < 4·10^18` (the remaining computational range).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA7918_conjecture2_R1_H2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → p ≤ 3000 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

/-- The remaining range. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1.H2 := by
  intro h1 h2 p c0 c1 c2
  by_cases h : p ≤ 3000
  · exact h1 p c0 c1 c2 h
  · exact h2 p c0 c1 c2 (by omega)

end OMA.R_OeisA7918_conjecture2_R1_H2_R1
