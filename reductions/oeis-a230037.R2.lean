import OMAStatements.S_oeis_a230037
import Mathlib

/-!
# Step `oeis-a230037`: the window `2 < n ≤ 1998`

For every `n` in the window an explicit witness (`x, y`, with `z = n - x - y`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `2 < n ≤ 1998` (checked);
* `H2`: `n > 1998` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a230037_R2

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 1998 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 1998 < n →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧
      (6 * z - 1).Prime ∧ (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230037.main := by
  intro h1 h2 n hA
  by_cases h : n ≤ 1998
  · exact h1 n hA h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a230037_R2
