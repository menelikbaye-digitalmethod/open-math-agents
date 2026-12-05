import OMAReductions.R_oeis_a230037_R1
import Mathlib

/-!
# Step `oeis-a230037.R1.H2`: the window `1002 < n ≤ 3000`

For every `n` in the window an explicit witness (`x, y`, with `z = n - x - y`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1002 < n ≤ 3000` (checked);
* `H2`: `n > 3000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a230037_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → 1002 < n → n ≤ 3000 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 3000 < n →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230037_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 3000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a230037_R1_H2_R1
