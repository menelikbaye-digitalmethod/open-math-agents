import Mathlib

/-!
# OEIS A348429: Palindromic perfect powers with palindromic base

Source: https://oeis.org/A348429
Credit: Sudharsan Rajendiran

A348429 lists the perfect powers `m^k` (`m ≥ 1`, `k ≥ 2`) such that `m` and `m^k` both are
palindromes (in base 10). The entry quotes G. J. Simmons' conjecture (see the Simmons link in the
entry, p. 98) that there are no palindromes of the form `m^k` for `k ≥ 5` and `m > 1`; according to
this conjecture, all terms are of the form `(palindrome)^k` with `2 ≤ k ≤ 4`. We state Simmons'
conjecture.

Conventions: a natural number `N` is a (base-10) palindrome when its list of decimal digits
`Nat.digits 10 N` equals its reverse.
-/

namespace OMA.S_oeis_a348429

/-- `N` is a palindrome in base 10. -/
def IsPalindrome (N : ℕ) : Prop := (Nat.digits 10 N).reverse = Nat.digits 10 N

theorem main : ∀ m k : ℕ, 1 < m → 5 ≤ k → ¬ IsPalindrome (m ^ k) := by
  sorry

end OMA.S_oeis_a348429
