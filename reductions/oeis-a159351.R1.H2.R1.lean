import OMAReductions.R_oeis_a159351_R1
import Mathlib
/-!
# A159351, step `oeis-a159351.R1.H2`: split at `n = 2000`
* `H1`: `n ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a159351_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 633 < n → n ≤ 2000 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 633 < n → 2000 < n →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a159351_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 2000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a159351_R1_H2_R1
