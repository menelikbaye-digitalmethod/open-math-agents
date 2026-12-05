import OMAReductions.R_OeisA219023_conjecture_2_R1
import Mathlib
/-!
# A219023 conjecture 2, step `OeisA219023.conjecture_2.R1.H2`: split at `n = 4500`
* `H1`: `n ≤ 4500` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 4500` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 3512 < n → 3568 < n → n ≤ 4500 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧
      Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 3512 < n → 3568 < n → 4500 < n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧
      Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 4500
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1
