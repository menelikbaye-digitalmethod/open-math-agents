import Mathlib

/-!
# A094740: numbers whose 4^k multiples have a unique partition into three positive squares

Source: https://oeis.org/A094740
Credit: @jarrettbranch

A094740 lists the numbers `n` such that `4^k n`, for `k >= 0`, are numbers having a unique
partition into three positive squares: `3, 6, 9, 11, 14, ..., 505, 793` (57 terms). The entry
records: *It is conjectured that this sequence is complete.*

Conventions:
* A partition of `m` into three positive squares is a triple `1 ≤ a ≤ b ≤ c` with
  `a^2 + b^2 + c^2 = m`.
* `4m` has exactly as many such partitions as `m`: squares are `0` or `1` mod 4, so
  `a^2 + b^2 + c^2 ≡ 0 (mod 4)` forces `a, b, c` all even, and halving is a bijection. So the
  condition for all `k ≥ 0` is the condition for `k = 0`. As in the data (and the companion
  A094739), the terms are the numbers not divisible by 4, since `4^k` times a term is not listed
  again (`12 = 4 * 3` is not a term).
* `main` states that the terms are exactly the 57 listed numbers.
-/

namespace OMA.S_oeis_a094740

/-- The number of partitions of `m` into three positive squares `a^2 + b^2 + c^2`,
`1 ≤ a ≤ b ≤ c`. -/
def partitions3 (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)).card

/-- The terms of A094740: numbers not divisible by 4 with a unique partition into three positive
squares (equivalently, all of whose `4^k` multiples have one). -/
def terms : Set ℕ := {n | ¬ 4 ∣ n ∧ partitions3 n = 1}

/-- OEIS A094740 conjecture: the sequence is complete. -/
theorem main : terms = {3, 6, 9, 11, 14, 17, 18, 19, 21, 22, 26, 29, 30, 34, 35, 42, 43, 45, 46,
    49, 50, 53, 61, 65, 67, 70, 73, 78, 82, 91, 93, 97, 106, 109, 115, 133, 142, 145, 157, 163, 169,
    190, 193, 202, 205, 235, 253, 265, 277, 298, 397, 403, 427, 442, 445, 505, 793} := by
  sorry

end OMA.S_oeis_a094740
