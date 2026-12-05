import OMAReductions.R_oeis_a242442_R1
import Mathlib
/-!
# A242442, step `oeis-a242442.R1.H2` (even `n`): split at `n = 2000`
* `H1`: `n ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a242442_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → n % 2 = 0 → n ≤ 2000 →
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 128 < n → n % 2 = 0 → 2000 < n →
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a242442_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 2000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a242442_R1_H2_R1
