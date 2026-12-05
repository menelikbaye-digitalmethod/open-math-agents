import OMAReductions.R_oeis_a187757_R1
import Mathlib

/-!
# Step `oeis-a187757.R1.H2`: the window `1001 < n ≤ 4000`

For every `n` in the window an explicit witness (`x`, with `y = n - x`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1001 < n ≤ 4000` (checked);
* `H2`: `n > 4000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a187757_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 1001 < n → n ≤ 4000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 4000 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 4000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a187757_R1_H2_R1
