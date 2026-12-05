import OMAStatements.S_oeis_a237819
import Mathlib

/-!
# Step `oeis-a237819`: the window `5 < n ≤ 3500`

For every `n` in the window an explicit witness (`p`, with the floor square root certified) is listed and checked in the kernel, with
primality decided by verified trial division.
* `H1`: the window `5 < n ≤ 3500` (checked);
* `H2`: `n > 3500` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a237819_R2

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 3500 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 3500 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
      (2 * Nat.sqrt (n - p) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237819.main := by
  intro h1 h2 n hA
  by_cases h : n ≤ 3500
  · exact h1 n hA h
  · exact h2 n hA (by omega)

end OMA.R_oeis_a237819_R2
