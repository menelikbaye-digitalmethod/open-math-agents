import OMAReductions.R_OeisA233864_conjecture_1_R1
import Mathlib
/-!
# A233864 conjecture 1, step `OeisA233864.conjecture_1.R1.H2`: split at `n = 1300`
* `H1`: `n ≤ 1300` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1300` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA233864_conjecture_1_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 150 < n → n ≤ 1300 →
    0 < OeisA233864.a n

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 150 < n → 1300 < n →
    0 < OeisA233864.a n

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 1300
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA233864_conjecture_1_R1_H2_R1
