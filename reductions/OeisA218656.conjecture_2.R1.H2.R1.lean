import OMAReductions.R_OeisA218656_conjecture_2_R1
import Mathlib
/-!
# A218656 conjecture 2, step `OeisA218656.conjecture_2.R1.H2`: split at `n = 2000`
* `H1`: `n ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA218656_conjecture_2_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 2000 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 2000 < n →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_2_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 2000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA218656_conjecture_2_R1_H2_R1
