import Mathlib

/-!
# OEIS A348320: non-palindromic perfect powers of palindromes (Simmons conjecture)

Source: https://oeis.org/A348320
Credit: Sudharsan Rajendiran

A348320 lists the perfect powers `m ^ k`, `k ≥ 2`, of palindromes `m` such that `m ^ k` is not a
palindrome. The entry recalls that G. J. Simmons conjectured that there are no palindromes of the
form `n ^ k` with `k ≥ 5` and `n > 1`; according to this conjecture, every `palindrome ^ k` with
`k ≥ 5` (and base `> 1`) is a term. We state both: Simmons's conjecture, and the consequence that
`m ^ k` is in A348320 for every palindrome `m > 1` and `k ≥ 5`.

Conventions: palindromes are in base 10; `x` is a palindrome when its decimal digit list equals
its reverse (`Nat.digits` is little-endian, which does not matter for this test). A number `x` is
a term of A348320 when `x = m ^ k` for some palindrome `m` and some `k ≥ 2`, and `x` is not a
palindrome.
-/

namespace OMA.S_oeis_a348320

/-- `x` is a base-10 palindrome. -/
def IsPal (x : ℕ) : Prop := (Nat.digits 10 x).reverse = Nat.digits 10 x

/-- `x` is a term of A348320: a perfect power of a palindrome that is not a palindrome. -/
def InA348320 (x : ℕ) : Prop := (∃ m k : ℕ, IsPal m ∧ 2 ≤ k ∧ x = m ^ k) ∧ ¬ IsPal x

theorem main :
    (∀ n k : ℕ, 1 < n → 5 ≤ k → ¬ IsPal (n ^ k)) ∧
      (∀ m k : ℕ, 1 < m → IsPal m → 5 ≤ k → InA348320 (m ^ k)) := by
  sorry

end OMA.S_oeis_a348320
