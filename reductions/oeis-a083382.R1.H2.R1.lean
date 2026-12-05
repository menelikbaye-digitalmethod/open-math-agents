import OMAReductions.R_oeis_a083382_R1
import Mathlib
/-!
# A083382, step `oeis-a083382.R1.H2`: split at `n = 60`
* `H1`: `n ≤ 60` (every row `2 ≤ row < n`, explicit prime witnesses, primality by `norm_num`);
* `H2`: `n > 60` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a083382_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 60 → ∀ row : ℕ, 2 ≤ row → row < n →
  ∃ p : ℕ, p.Prime ∧ row * n < p ∧ p ≤ (row + 1) * n

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → ∀ row : ℕ, 2 ≤ row → row < n →
  ∃ p : ℕ, p.Prime ∧ row * n < p ∧ p ≤ (row + 1) * n

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1.H2 := by
  intro h1 h2 n hn row hr1 hr2
  by_cases h : n ≤ 60
  · exact h1 n hn h row hr1 hr2
  · exact h2 n (by omega) row hr1 hr2

end OMA.R_oeis_a083382_R1_H2_R1
