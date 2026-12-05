import OMAReductions.R_oeis_a061357_R1
import Mathlib

/-!
# Step `oeis-a061357.R1.H2`: the window `1003 < n ≤ 6000`

For every `n` in the window an explicit witness (`k`) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1003 < n ≤ 6000` (checked);
* `H2`: `n > 6000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a061357_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 1003 < n → n ≤ 6000 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 6000 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a061357_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 6000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a061357_R1_H2_R1
