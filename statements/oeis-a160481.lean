import Mathlib

namespace OMA.S_oeis_a160481

/-- The Beta triangle A160480, `beta n m = BETA(n, m)` for `1 ≤ m < n`, given by the OEIS
relations `BETA(n, m) = (2n-3)^2 * BETA(n-1, m) - BETA(n-1, m-1)` for `m ≥ 2`,
`BETA(n, 1) = (2n-3)^2 * BETA(n-1, 1) - (2n-4)!` and `BETA(n, n) = 0`.
Rows start `-1`; `-11, 1`; `-299, 36, -1`. Entries outside `1 ≤ m < n` are `0`. -/
def beta : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 =>
    if n ≤ m then 0
    else if m = 0 then (2 * (n : ℤ) - 1) ^ 2 * beta n 1 - ((2 * n - 2).factorial : ℤ)
    else (2 * (n : ℤ) - 1) ^ 2 * beta n (m + 1) - beta n m

/-- A160481: row sums of the Beta triangle, `a n = ∑_{m=1}^{n-1} BETA(n, m)`
(`a 2 = -1`, `a 3 = -10`, `a 4 = -264`, `a 5 = -13392`). -/
def a (n : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 (n - 1), beta n m

/-- Conjecture (C. P. Herzog, OEIS A160481):
`a(n) = (2n-3)! - 2^(2n-3) * (n-1)! * (n-2)!` for `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    a n = ((2 * n - 3).factorial : ℤ)
      - 2 ^ (2 * n - 3) * ((n - 1).factorial : ℤ) * ((n - 2).factorial : ℤ) := by
  sorry

end OMA.S_oeis_a160481
