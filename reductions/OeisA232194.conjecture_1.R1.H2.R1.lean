import OMAReductions.R_OeisA232194_conjecture_1_R1
import Mathlib
/-!
# A232194 conjecture 1, step `OeisA232194.conjecture_1.R1.H2`: split at `n = 1500`
* `H1`: `n ≤ 1500` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1500` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA232194_conjecture_1_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 120 < n → n ≤ 1500 →
    OeisA232194.a n > 0

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 120 < n → 1500 < n →
    OeisA232194.a n > 0

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_1_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 1500
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA232194_conjecture_1_R1_H2_R1
