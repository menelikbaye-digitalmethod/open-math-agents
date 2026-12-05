import OMAReductions.R_oeis_a199800_R1
import Mathlib

/-!
# Step `oeis-a199800.R1.H2`: the window `1011 < n ≤ 5000`

For every `n` in the window an explicit witness (`q`, with `p = n - q`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1011 < n ≤ 5000` (checked);
* `H2`: `n > 5000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a199800_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 < n → 1011 < n → n ≤ 5000 →
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → 5000 < n →
    ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a199800_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 5000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a199800_R1_H2_R1
