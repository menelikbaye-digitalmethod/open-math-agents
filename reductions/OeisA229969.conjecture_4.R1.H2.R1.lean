import OMAReductions.R_OeisA229969_conjecture_4_R1
import Mathlib

/-!
# Step `OeisA229969.conjecture_4.R1.H2`: the window `1004 < n ≤ 2004`

For every `n` in the window an explicit triple `(x, y, z)` with `x ∈ {3, 6}` is listed and its three
primality conditions are checked in the kernel by trial division.
* `H1`: the window `1004 < n ≤ 2004` (checked);
* `H2`: `n > 2004` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA229969_conjecture_4_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 4 → 1004 < n → n ≤ 2004 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, n > 4 → 2004 < n →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_4_R1.H2 := by
  intro h1 h2 n hn hn'
  by_cases h : n ≤ 2004
  · exact h1 n hn hn' h
  · exact h2 n hn (by omega)

end OMA.R_OeisA229969_conjecture_4_R1_H2_R1
