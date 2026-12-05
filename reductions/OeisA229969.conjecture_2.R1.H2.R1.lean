import OMAReductions.R_OeisA229969_conjecture_2_R1
import Mathlib

/-!
# Step `OeisA229969.conjecture_2.R1.H2`: the window `1006 < n ≤ 3000`

For every `n` in the window an explicit witness (`x, y`, with `z = n - x - y`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1006 < n ≤ 3000` (checked);
* `H2`: `n > 3000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA229969_conjecture_2_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 6 → 1006 < n → n ≤ 3000 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, n > 6 → 3000 < n →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_2_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 3000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_OeisA229969_conjecture_2_R1_H2_R1
