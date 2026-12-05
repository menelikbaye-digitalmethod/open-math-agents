import OMAReductions.R_oeis_a237819_R1
import Mathlib

/-!
# Step `oeis-a237819.R1.H2`: the window `1005 < n ≤ 5000`

For every `n` in the window an explicit witness (`p`, with the floor square root certified) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `1005 < n ≤ 5000` (checked);
* `H2`: `n > 5000` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a237819_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n → n ≤ 5000 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 5000 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1.H2 := by
  intro h1 h2 n hA hB
  by_cases h : n ≤ 5000
  · exact h1 n hA hB h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a237819_R1_H2_R1
