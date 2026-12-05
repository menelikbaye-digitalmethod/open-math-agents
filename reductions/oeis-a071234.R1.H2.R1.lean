import OMAReductions.R_oeis_a071234_R1
import Mathlib
/-!
# A071234, step `oeis-a071234.R1.H2`: split at `n = 500`
* `H1`: `n ≤ 500` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 500` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a071234_R1_H2_R1
open OMA.S_oeis_a071234
/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 5 ≠ 2 → n ≤ 500 →
    ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 5 ≠ 2 → 500 < n →
    ∃ p : ℕ, Nat.Prime p ∧ BeginsAndEndsWith p (2 * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a071234_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 500
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a071234_R1_H2_R1
