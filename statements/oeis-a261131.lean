import Mathlib

/-!
# OEIS A261131: number of ways to write n as the sum of 3 positive palindromes

Source: https://oeis.org/A261131
Credit: Sudharsan Rajendiran

A261131(n) is the number of ways to write `n` as the sum of 3 positive (decimal) palindromes. The
OEIS entry states the conjecture `a(n) > 0` for `n > 2`, i.e. every number greater than 2 can be
written as the sum of 3 positive palindromes (noted there as proved, see the links of the entry).
We state this existence claim directly.

Conventions: `m` is a decimal palindrome when its list of decimal digits `Nat.digits 10 m` equals
its reverse; summands are required to be positive.
-/

namespace OMA.S_oeis_a261131

/-- `m` is a palindrome in base 10. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- Every integer `n > 2` is a sum of three positive decimal palindromes. -/
theorem main : ∀ n : ℕ, 2 < n →
    ∃ p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ IsPal p ∧ IsPal q ∧ IsPal r ∧ p + q + r = n := by
  sorry

end OMA.S_oeis_a261131
