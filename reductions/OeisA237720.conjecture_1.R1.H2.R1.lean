import OMAReductions.R_OeisA237720_conjecture_1_R1
import Mathlib
/-!
# A237720 conjecture 1, step `OeisA237720.conjecture_1.R1.H2`: split at `n = 7000`
* `H1`: `n ≤ 7000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 7000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA237720_conjecture_1_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 4000 < n → n ≤ 7000 →
    0 < OeisA237720.a n

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 4000 < n → 7000 < n →
    0 < OeisA237720.a n

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_1_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 7000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA237720_conjecture_1_R1_H2_R1
