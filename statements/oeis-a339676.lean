import Mathlib

/-!
# OEIS A339676: nonpalindromic numbers that are products of repunits

Source: https://oeis.org/A339676
Credit: Sudharsan Rajendiran

A339676 lists the nonpalindromic numbers (in base 10) that are products of repunits. The entry
records the conjecture of G. J. Simmons that there are no palindromes of the form `n^k` with
`k ≥ 5` and `n > 1`; according to that conjecture, high powers of repunits such as `11^k` belong to
the sequence. We state Simmons's conjecture itself.

Conventions: a natural number `m` is a (base-10) palindrome when its list of decimal digits
`Nat.digits 10 m` equals its own reverse.
-/

namespace OMA.S_oeis_a339676

/-- `m` is a palindrome in base 10. -/
def IsPalindrome (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

theorem main : ∀ n k : ℕ, 1 < n → 5 ≤ k → ¬ IsPalindrome (n ^ k) := by
  sorry

end OMA.S_oeis_a339676
