import OMAReductions.R_OeisA219023_conjecture_4_R1
import Mathlib
/-!
# A219023 conjecture 4, step `OeisA219023.conjecture_4.R1.H2`: split at `n = 20030`
* `H1`: `n ≤ 20030` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 20030` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA219023_conjecture_4_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 20000 < n → n ≤ 20030 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → 20030 < n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_4_R1.H2 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 20030
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_OeisA219023_conjecture_4_R1_H2_R1
