import OMAReductions.R_OeisA255916_conjecture_1_R1
import Mathlib
/-!
# A255916 conjecture 1, step `OeisA255916.conjecture_1.R1.H1`: split at `n = 1000`
* `H1`: `n ≤ 1000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 1000 →
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧
    u % 2 = 1

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    ∃ u v w : ℤ, 21 * u ^ 2 + 280 * v ^ 2 + 15 * w ^ 2 = 840 * (n : ℤ) + 844 ∧
    u % 2 = 1

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1.H1 := by
  intro h1 h2 n 
  by_cases h : n ≤ 1000
  · exact h1 n  h
  · exact h2 n  (by omega)

end OMA.R_OeisA255916_conjecture_1_R1_H1_R1
