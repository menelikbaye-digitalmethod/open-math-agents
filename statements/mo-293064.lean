import Mathlib

/-!
# Maximum number of edges on 2^(k-1)+s vertices of a k-dimensional cube

Source: https://mathoverflow.net/questions/293064
Credit: @zarnab222-dev

For even k the source compares the bound floor(v_G log_2 v_G / 2) at v_G = 2^(k-1) + 1 with the
edge count of a subcube plus one vertex, using the displayed chain
floor((2^(k-1)+1) log_2(2^(k-1)+1) / 2) >= floor((2^(k-1)+1)(k-1)/2)
  = ((2^(k-1)+1)(k-1) - 1)/2 = (k-1) 2^(k-2) + (k-2)/2.
This chain is stated here for every even k >= 2: the first two terms are real numbers under
Int.floor, with log_2 = Real.logb 2; the last two are integers, where / is division of integers
(exact here, since (2^(k-1)+1)(k-1) is odd and k is even).
-/

namespace OMA.S_mo_293064

theorem main : ∀ k : ℕ, 2 ≤ k → Even k →
    ⌊((2 : ℝ) ^ (k - 1) + 1) * Real.logb 2 ((2 : ℝ) ^ (k - 1) + 1) / 2⌋ ≥
        ⌊((2 : ℝ) ^ (k - 1) + 1) * ((k : ℝ) - 1) / 2⌋ ∧
      ⌊((2 : ℝ) ^ (k - 1) + 1) * ((k : ℝ) - 1) / 2⌋ =
        (((2 : ℤ) ^ (k - 1) + 1) * ((k : ℤ) - 1) - 1) / 2 ∧
      (((2 : ℤ) ^ (k - 1) + 1) * ((k : ℤ) - 1) - 1) / 2 =
        ((k : ℤ) - 1) * 2 ^ (k - 2) + ((k : ℤ) - 2) / 2 := by
  sorry

end OMA.S_mo_293064
