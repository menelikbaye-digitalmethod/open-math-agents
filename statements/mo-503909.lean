import Mathlib

/-!
# Products of two integers that share none of their digits

Source: https://mathoverflow.net/questions/503909
Problem posted on MathOverflow (CC BY-SA 4.0).

Call a positive integer cute if it is the product of two integers greater than `1` that share
none of their (decimal) digits. At most `199` consecutive integers can all be cute. The question
asks for the largest `K` such that there are infinitely many runs of `K` consecutive cute
integers.

`main` records the first step from the comments on the thread: `K ≥ 3`, since
`10ⁿ - 2 = 2 × 49⋯9`, `10ⁿ - 1 = 9 × 11⋯1` and `10ⁿ = 2 × 50⋯0` are all cute. (Much longer
runs were found later in the thread; the exact value of `K` is not formalized.)
-/

namespace OMA.S_mo_503909

/-- `n` is the product of two integers greater than `1` with no decimal digit in common. -/
def Cute (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a * b ∧ ∀ d ∈ Nat.digits 10 a, d ∉ Nat.digits 10 b

/-- There are infinitely many runs of three consecutive cute integers. -/
theorem main : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Cute n ∧ Cute (n + 1) ∧ Cute (n + 2) := by
  sorry

end OMA.S_mo_503909
