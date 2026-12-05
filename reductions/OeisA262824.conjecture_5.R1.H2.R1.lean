import OMAReductions.R_OeisA262824_conjecture_5_R1
import Mathlib
/-!
# A262824 conjecture 5, step `OeisA262824.conjecture_5.R1.H2`: split at `n = 8000`
* `H1`: `n ≤ 8000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 8000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA262824_conjecture_5_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 4999 < n → n ≤ 8000 →
    ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 4999 < n → 8000 < n →
    ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_5_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 8000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA262824_conjecture_5_R1_H2_R1
