import OMAReductions.R_OeisA262813_conjecture_1_R1
import Mathlib

/-!
# Step `OeisA262813.conjecture_1.R1.H3`: the window `90 ≤ n ≤ 4000`

For every `n` in the window an explicit `(x, u, v)` with `8n + 1 = 8x³ + u² + 2v²` is listed, together
with `s` certifying `s² < n - x³ < (s + 1)²`, so `n - x³` is not a square.
* `H1`: `90 ≤ n ≤ 4000` (checked);
* `H2`: `n > 4000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA262813_conjecture_1_R1_H3_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 90 ≤ n → n ≤ 4000 →
    ∃ x u v : ℕ, ¬ IsSquare (n - x ^ 3) ∧
      8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n →
    ∃ x u v : ℕ, ¬ IsSquare (n - x ^ 3) ∧
      8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2

theorem main : H1 → H2 → OMA.R_OeisA262813_conjecture_1_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA262813_conjecture_1_R1_H3_R1
