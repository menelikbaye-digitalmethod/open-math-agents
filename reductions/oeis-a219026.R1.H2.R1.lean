import OMAReductions.R_oeis_a219026_R1
import Mathlib
/-!
# A219026, step `oeis-a219026.R1.H2` (even `n`): split at `n = 1000`
* `H1`: `n ≤ 1000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a219026_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 150 < n → Even n → n ≤ 1000 →
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 150 < n → Even n → 1000 < n →
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 1000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a219026_R1_H2_R1
