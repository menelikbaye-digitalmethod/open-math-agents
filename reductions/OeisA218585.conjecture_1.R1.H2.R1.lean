import OMAReductions.R_OeisA218585_conjecture_1_R1
import Mathlib
/-!
# A218585 conjecture 1, step `OeisA218585.conjecture_1.R1.H2`: split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA218585_conjecture_1_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 3000 →
    0 < OeisA218585.a n

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 3000 < n →
    0 < OeisA218585.a n

theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 3000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA218585_conjecture_1_R1_H2_R1
