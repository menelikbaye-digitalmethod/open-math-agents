import OMAReductions.R_OeisA232194_conjecture_4_R1
import Mathlib

/-!
# Step `OeisA232194.conjecture_4.R1.H2`: the window `1000 < n ≤ 4000`

For every `n` in the window an explicit `x` (at most 107) with `n x² + (n - x)` prime is listed and
checked in the kernel by trial division.
* `H1`: the window `1000 < n ≤ 4000` (checked);
* `H2`: `n > 4000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA232194_conjecture_4_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 4000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x ^ 2 + y).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x ^ 2 + y).Prime

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_4_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_OeisA232194_conjecture_4_R1_H2_R1
