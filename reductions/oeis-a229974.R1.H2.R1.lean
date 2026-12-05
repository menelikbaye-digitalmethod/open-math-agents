import OMAReductions.R_oeis_a229974_R1
import Mathlib
/-!
# A229974, step `oeis-a229974.R1.H2`: split at `n = 1800`
* `H1`: `n ≤ 1800` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1800` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a229974_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → 810 < n → n ≤ 1800 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → 810 < n → 1800 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a229974_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 1800
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a229974_R1_H2_R1
