import Mathlib

/-!
# OEIS A320627: a(n) = A006134(A038754(n) - 1)/3^n

Source: https://oeis.org/A320627
Credit: Sudharsan Rajendiran

A320627(n) (offset 0) is `A006134(A038754(n) - 1)/3^n`, where `A006134(m) = Sum_{k=0..m} binomial(2k, k)`
and `A038754(2m) = 3^m`, `A038754(2m+1) = 2 * 3^m`. The OEIS entry notes that `a(n)` is always an
integer and conjectures that, for `n > 1`, `a(n) ≡ 1 (mod 27)` for even `n` and `a(n) ≡ 13 (mod 27)`
for odd `n`.

Conventions: the quotient is natural-number division `/` (exact, as noted in the entry); the
congruences are stated with `%` on `ℕ`.
-/

namespace OMA.S_oeis_a320627

/-- A006134(m) = Sum_{k=0..m} binomial(2k, k). -/
def A006134 (m : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), Nat.choose (2 * k) k

/-- A038754(n): `3^(n/2)` for even `n` and `2 * 3^((n-1)/2)` for odd `n`. -/
def A038754 (n : ℕ) : ℕ := if n % 2 = 0 then 3 ^ (n / 2) else 2 * 3 ^ (n / 2)

/-- A320627(n) = A006134(A038754(n) - 1)/3^n. -/
def a (n : ℕ) : ℕ := A006134 (A038754 n - 1) / 3 ^ n

theorem main : ∀ n : ℕ, 1 < n → a n % 27 = if n % 2 = 0 then 1 else 13 := by
  sorry

end OMA.S_oeis_a320627
