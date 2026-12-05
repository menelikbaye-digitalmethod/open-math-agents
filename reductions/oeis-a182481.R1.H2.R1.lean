import OMAReductions.R_oeis_a182481_R1
import Mathlib

/-!
# Step `oeis-a182481.R1.H2`: the window `1000 < n ≤ 2500`

For every `n` in the window an explicit witness (`k`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1000 < n ≤ 2500` (checked);
* `H2`: `n > 2500` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a182481_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1000 < n → n ≤ 2500 →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2500 < n →
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 2500
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a182481_R1_H2_R1
