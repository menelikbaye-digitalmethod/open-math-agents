import OMAReductions.R_OeisA230507_conjecture_1_R1
import Mathlib
/-!
# A230507 conjecture 1, step `OeisA230507.conjecture_1.R1.H2`: split at `n = 1200`
* `H1`: `n ≤ 1200` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1200` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA230507_conjecture_1_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → n ≤ 1200 →
    OeisA230507.a n > 0

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 1200 < n →
    OeisA230507.a n > 0

theorem main : H1 → H2 → OMA.R_OeisA230507_conjecture_1_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 1200
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA230507_conjecture_1_R1_H2_R1
