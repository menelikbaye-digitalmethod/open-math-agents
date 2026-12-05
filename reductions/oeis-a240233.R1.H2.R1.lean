import OMAReductions.R_oeis_a240233_R1
import Mathlib
/-!
# A240233, step `oeis-a240233.R1.H2`: split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a240233_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → 1000 < n → n ≤ 3000 →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 1000 < n → 3000 < n →
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem main : H1 → H2 → OMA.R_oeis_a240233_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a240233_R1_H2_R1
