import OMAReductions.R_oeis_a230194_R1
import Mathlib
/-!
# A230194, step `oeis-a230194.R1.H2`: split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a230194_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → 1005 < n → n ≤ 3000 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → 1005 < n → 3000 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * x - 5).Prime ∧ (6 * x + 5).Prime ∧
      (6 * y - 1).Prime ∧ (6 * y - 5).Prime ∧ (6 * y + 5).Prime ∧ (6 * (x + y) + 5).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z - 5).Prime ∧ (6 * z + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230194_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a230194_R1_H2_R1
