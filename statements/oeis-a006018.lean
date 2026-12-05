import Mathlib

namespace OMA.S_oeis_a006018

private def boundary (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 2 then 0 else i

/-- The center-two tripod completion array has the specified boundary
row and column. Every interior entry is the mex of the entries
strictly to its left and strictly above it. -/
private def isCompletionArray (C : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, C 0 i = boundary i ∧ C i 0 = boundary i) ∧
    ∀ i j : ℕ, 0 < i → 0 < j →
      IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)

private def additivePeriod (C : ℕ → ℕ → ℕ) (i p : ℕ) : Prop :=
  0 < p ∧ ∃ N : ℕ, ∀ j ≥ N, C i (j + p) = C i j + p

/-- The conjectured divisibilities for the least eventual additive
periods of the rows of the center-two tripod Nim array.
Source: OEIS A006018, Hennessey's conjectures of April 27, 2024. -/
theorem main :
    ∀ C : ℕ → ℕ → ℕ, isCompletionArray C →
    ∀ period : ℕ → ℕ, (∀ i, IsLeast {p | additivePeriod C i p} (period i)) →
    ∀ k : ℕ, 0 < k →
      period (8 * k - 1) ∣ 8 * k ∧
        (((period (8 * k) ∣ 8 * k) ∧
          (period (8 * k + 1) ∣ 8 * k + 2) ∧
          (period (8 * k + 2) ∣ 2 * (4 * k + 1) * (4 * k + 2)) ∧
          (period (8 * k + 3) ∣ 2 * (4 * k + 1) * (4 * k + 2))) ∨
        ((period (8 * k) ∣ 8 * k * (4 * k + 1)) ∧
          (period (8 * k + 1) ∣ 8 * k * (4 * k + 1)))) := by
  sorry

end OMA.S_oeis_a006018
