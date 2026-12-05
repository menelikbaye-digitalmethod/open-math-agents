import OMAReductions.R_oeis_a046927_R1
import Mathlib
/-!
# Lemoine, step `oeis-a046927.R1.H1`: split at `n = 5000`
* `H1`: `n ≤ 5000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 5000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a046927_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → Odd n → n ≤ 5000 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → Odd n → 5000 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q

theorem main : H1 → H2 → OMA.R_oeis_a046927_R1.H1 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 5000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a046927_R1_H1_R1
