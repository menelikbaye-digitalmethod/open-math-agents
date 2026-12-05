import Mathlib

/-!
# A265481: numbers k such that 9^k - 3^k - 1 is prime

Source: https://oeis.org/A265481
Credit: @jarrettbranch

A265481 lists the numbers `k` such that `9^k - 3^k - 1` is prime:
`1, 2, 3, 6, 7, 20, 35, 36, 140, 523, ...` (offset 1). The entry records:
*Conjectures: a(n) is not of the form 7*k+4 or 8*k.*

Conventions:
* `k` ranges over positive integers. `9^k - 3^k - 1` is computed in `ℕ`, where it is exact
  (`9^k ≥ 3^k + 1` for `k ≥ 1`).
* "Not of the form `7m + 4` or `8m`" is `k % 7 ≠ 4` and `k % 8 ≠ 0`.
-/

namespace OMA.S_oeis_a265481

/-- OEIS A265481 conjectures: if `9^k - 3^k - 1` is prime (with `k ≥ 1`), then `k ≢ 4 (mod 7)` and
`k ≢ 0 (mod 8)`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → (9 ^ k - 3 ^ k - 1).Prime → k % 7 ≠ 4 ∧ k % 8 ≠ 0 := by
  sorry

end OMA.S_oeis_a265481
