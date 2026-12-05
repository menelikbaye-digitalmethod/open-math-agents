import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1
import Mathlib
/-!
# Step `OeisA232616.conjecture_3.R1.H1.R1.H1`: `x^n + n` modulo `3` and `5`
For odd `n`, `x^n ≡ x (mod 3)`; for `n ≡ 1 (mod 4)`, `x^n ≡ x (mod 5)` (Fermat). So
`x^n + n ≡ x + n` modulo `3` and `5`, and squares are `0, 1 (mod 3)` and `0, 1, 4 (mod 5)`.
* `H1`: `x + n ≡ 2 (mod 3)`;
* `H2`: `x + n ≡ 2, 3 (mod 5)`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1

/-- Excluded modulo `3`. -/
def H1 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    Even x → n % 8 = 1 →
    (x + n) % 3 = 2 → x ^ n + n ≠ z ^ 2

/-- Excluded modulo `5`. -/
def H2 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    Even x → n % 8 = 1 →
    ((x + n) % 5 = 2 ∨ (x + n) % 5 = 3) → x ^ n + n ≠ z ^ 2

/-- The remaining classes. -/
def H3 : Prop := ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n →
    Even x → n % 8 = 1 →
    (x + n) % 3 ≠ 2 → (x + n) % 5 ≠ 2 → (x + n) % 5 ≠ 3 → x ^ n + n ≠ z ^ 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1.H1 := by
  intro h1 h2 h3 x z n c1 c2 c3 c4 c5 c6
  by_cases d1 : (x + n) % 3 = 2
  · exact h1 x z n c1 c2 c3 c4 c5 c6 d1
  by_cases d2 : (x + n) % 5 = 2 ∨ (x + n) % 5 = 3
  · exact h2 x z n c1 c2 c3 c4 c5 c6 d2
  push_neg at d2
  exact h3 x z n c1 c2 c3 c4 c5 c6 d1 d2.1 d2.2

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1
