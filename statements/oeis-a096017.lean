import Mathlib

/-!
# A096017: numbers whose 4^k multiples have a unique partition into three distinct positive squares

Source: https://oeis.org/A096017
Credit: @jarrettbranch

A096017 lists the numbers `n` such that `4^k*n`, for `k >= 0`, have a unique partition into three
distinct positive squares: `14, 21, 26, 29, 30, ..., 1467, 1507` (102 terms). The entry records:
*It is conjectured that this sequence is complete.*

Conventions:
* A partition of `m` into three distinct positive squares is a triple `1 ≤ a < b < c` with
  `a^2 + b^2 + c^2 = m`.
* `4m` has exactly as many such partitions as `m`: `a^2 + b^2 + c^2 ≡ 0 (mod 4)` forces `a, b, c`
  all even, and halving is a bijection that keeps them distinct and positive. So the condition for
  all `k ≥ 0` is the condition for `k = 0`. As in the data, the terms are the numbers not divisible
  by 4 (`4^k` times a term is not listed again).
* `main` states that the terms are exactly the 102 listed numbers.
-/

namespace OMA.S_oeis_a096017

/-- The number of partitions of `m` into three distinct positive squares `a^2 + b^2 + c^2`,
`1 ≤ a < b < c`. -/
def partitions3 (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)).card

/-- The terms of A096017: numbers not divisible by 4 with a unique partition into three distinct
positive squares (equivalently, all of whose `4^k` multiples have one). -/
def terms : Set ℕ := {n | ¬ 4 ∣ n ∧ partitions3 n = 1}

/-- OEIS A096017 conjecture: the sequence is complete. -/
theorem main : terms = {14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} := by
  sorry

end OMA.S_oeis_a096017
