import Mathlib

/-!
# A087262: integer quotient of largest and initial values in the 3x+1 iteration

Source: https://oeis.org/A087262
Credit: @jarrettbranch

A087262 is the integer quotient of the largest value (the peak) and the initial value `n` of the
`3x+1` iteration started at `n`: `1, 1, 5, 1, 3, 2, 7, ...`. The entry records:
*It is conjectured that if peak/initial value is an integer then it equals 1.*

Conventions:
* The `3x+1` map is `n ↦ n / 2` for even `n` and `n ↦ 3n + 1` for odd `n`. The trajectory of `n` is
  `{f^[k] n : k ≥ 0}`, and its peak is the largest value on it.
* The peak exists exactly when the trajectory is bounded (which the Collatz conjecture asserts). The
  conjecture is about that peak, so `main` assumes the trajectory is bounded and takes the peak as
  its `sSup`. "peak/initial value is an integer" means `n ∣ peak`, and "equals 1" means
  `peak = n`.
-/

namespace OMA.S_oeis_a087262

/-- The `3x+1` map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The trajectory of `n` under the `3x+1` map. -/
def trajectory (n : ℕ) : Set ℕ := Set.range (fun k : ℕ => collatz^[k] n)

/-- OEIS A087262 conjecture: for `n ≥ 1` with a bounded trajectory, if the peak is a multiple of
`n`, then the peak is `n` itself. -/
theorem main : ∀ n : ℕ, 1 ≤ n → BddAbove (trajectory n) →
    n ∣ sSup (trajectory n) → sSup (trajectory n) = n := by
  sorry

end OMA.S_oeis_a087262
