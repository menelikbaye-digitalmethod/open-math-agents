import Mathlib

/-!
# OEIS A329254: smallest decimal palindrome k ≥ n that is also a palindrome in base n

Source: https://oeis.org/A329254
Credit: Sudharsan Rajendiran

A329254(n) is the smallest palindrome `k` (in base 10), not less than `n`, such that `k` is also a
palindrome in base `n`. Chai Wah Wu conjectured (Nov 17 2019) that `a(n)` written in base `n` has 3 or
fewer digits.

Conventions: `k` is a palindrome in base `b` when its digit list `Nat.digits b k` equals its reverse.
For `n ≥ 2` a number has at most 3 base-`n` digits exactly when it is `< n^3`. Since `a(n)` is the least
admissible `k`, the conjecture says precisely that for every `n ≥ 2` some admissible `k` (`n ≤ k`,
palindromic in bases 10 and `n`) satisfies `k < n^3`; we state it in this form, which also asserts
that `a(n)` exists.
-/

namespace OMA.S_oeis_a329254

/-- `k` is a palindrome in base `b`. -/
def IsPalindromeIn (b k : ℕ) : Prop := (Nat.digits b k).reverse = Nat.digits b k

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ k : ℕ, n ≤ k ∧ k < n ^ 3 ∧ IsPalindromeIn 10 k ∧ IsPalindromeIn n k := by
  sorry

end OMA.S_oeis_a329254
