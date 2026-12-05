import OMAReductions.R_oeis_a057368_R1
import Mathlib
/-!
# A057368, step `oeis-a057368.R1.H1` (even `n`): split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a057368_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, Even n → 0 < n → n ≤ 3000 →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, Even n → 0 < n → 3000 < n →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1.H1 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a057368_R1_H1_R1
