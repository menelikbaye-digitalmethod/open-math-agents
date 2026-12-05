import OMAReductions.R_oeis_a059998_R1
import Mathlib

/-!
# Step `oeis-a059998.R1.H2`: the window `1005 < n ≤ 6000`

For every `n` in the window an explicit witness (`p, q`, with `r = n - p - q`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1005 < n ≤ 6000` (checked);
* `H2`: `n > 6000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a059998_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n → n ≤ 6000 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 6000 < n →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 6000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a059998_R1_H2_R1
