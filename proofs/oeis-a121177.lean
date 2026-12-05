import OMAStatements.S_oeis_a121177
import Mathlib

/-!
OEIS A121177. For an even index `r = 2 n` the sign factor is `3 - 2 = 1` and `r / 2 = n`, so
`a n = 5 ^ (n - 1) / 2 - 1 / 2 = (5 ^ n - 5) / 10`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  unfold OMA.S_oeis_a121177.a OMA.S_oeis_a121177.m
  have h1 : ((-1 : ℚ)) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  have h2 : 2 * n / 2 = n := Nat.mul_div_cancel_left n (by norm_num)
  have h3 : (5 : ℚ) ^ ((n : ℤ) - 1) = (5 : ℚ) ^ n / 5 := by
    rw [zpow_sub₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast, zpow_one]
  rw [h1, h2, h3]
  ring
