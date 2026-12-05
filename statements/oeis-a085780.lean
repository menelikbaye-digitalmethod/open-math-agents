import Mathlib

/-!
# A085780: counting products of two triangular numbers

Source: https://oeis.org/A085780
Credit: @retiredrats

The entry conjectures that the count up to x is about √x log x.
We express this as upper and lower bounds up to positive constant factors.
Each product is counted once regardless of how many representations it has.
-/

namespace OMA.S_oeis_a085780

/-- The k-th triangular number, including zero. -/
def triangular (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Count the distinct products of two triangular numbers at most x. -/
noncomputable def count (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x + 1)).filter fun m =>
    ∃ i j : ℕ, triangular i * triangular j = m).card

/-- The count of distinct products has order √x log x. -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
        c * (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) ≤ (count x : ℝ) ∧
        (count x : ℝ) ≤ C * (Real.sqrt (x : ℝ) * Real.log (x : ℝ)) := by
  sorry

end OMA.S_oeis_a085780
