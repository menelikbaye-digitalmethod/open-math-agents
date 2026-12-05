import Mathlib

/-!
# OEIS A274264: squarefree integers congruent to 5, 6, 7 mod 8 up to 10^n

Source: https://oeis.org/A274264
Credit: Sudharsan Rajendiran

A274264(n) is the number of squarefree positive integers `k ≤ 10^n` with `k ≡ 5, 6` or `7 (mod 8)`
(offset 1; data 3, 33, 308, 3050, ...). The entry (Frank M Jackson, 2016) states that empirically
`a(n)/10^n` tends to `3/π^2` (A104141). We state this limit claim.

Conventions: `a n` counts `k ∈ [1, 10^n]` with `Squarefree k` and `k % 8 ∈ {5, 6, 7}`; the limit is
taken in `ℝ`. The value at `n = 0` is irrelevant for the limit.
-/

namespace OMA.S_oeis_a274264

/-- A274264(n): the number of squarefree `k` with `1 ≤ k ≤ 10^n` and `k ≡ 5, 6, 7 (mod 8)`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter
    (fun k => Squarefree k ∧ (k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7))).card

/-- Conjectured: `a(n) / 10^n → 3 / π^2`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop
      (nhds (3 / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a274264
