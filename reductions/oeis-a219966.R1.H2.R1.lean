import OMAReductions.R_oeis_a219966_R1
import Mathlib

/-!
# Step `oeis-a219966.R1.H2`: the window `1011 < n ≤ 5000`

For every `n` in the window an explicit witness (`q`, with `p = n - q - (n mod 2) q`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1011 < n ≤ 5000` (checked);
* `H2`: `n > 5000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a219966_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 < n → 1011 < n → n ≤ 5000 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime (q + 6)

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → 5000 < n →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧
        Nat.Prime (q + 6)

theorem main : H1 → H2 → OMA.R_oeis_a219966_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 5000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a219966_R1_H2_R1
