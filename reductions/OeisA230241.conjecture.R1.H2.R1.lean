import OMAReductions.R_OeisA230241_conjecture_R1
import Mathlib
/-!
# A230241 conjecture, step `OeisA230241.conjecture.R1.H2`: split at `n = 6000`
* `H1`: `n ≤ 6000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 6000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA230241_conjecture_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 4000 < n → n ≤ 6000 →
    0 < OeisA230241.a n

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 4000 < n → 6000 < n →
    0 < OeisA230241.a n

theorem main : H1 → H2 → OMA.R_OeisA230241_conjecture_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 6000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA230241_conjecture_R1_H2_R1
