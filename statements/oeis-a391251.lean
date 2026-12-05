import Mathlib

/-!
# OEIS A391251: numbers k such that the square of the Stern polynomial B(k,x) is a Stern polynomial

Source: https://oeis.org/A391251
Credit: Sudharsan Rajendiran

A391251 lists the positive integers `k` such that `B(k,x)^2` is again a Stern polynomial, i.e.
`B(k,x)^2 = B(m,x)` for some `m`. The entry conjectures that the odd terms
`1, 3, 7, 15, 27, 31, 63, 127, ...` are exactly the binary palindromes (A006995) that are equal to
`(2^n - 1)^(2e - 1)` for some `n, e ≥ 1`. We state this as an equality of sets.

Conventions: the Stern polynomials (A125184) are `B(0) = 0`, `B(1) = 1`, `B(2n) = x B(n)` and
`B(2n+1) = B(n) + B(n+1)`, as polynomials over `ℤ`. A binary palindrome is a number whose binary
digit list equals its reverse.
-/

namespace OMA.S_oeis_a391251

open Polynomial

/-- The Stern polynomial `B(n,x)`: `B(0) = 0`, `B(1) = 1`, `B(2n) = x B(n)`,
`B(2n+1) = B(n) + B(n+1)`. -/
noncomputable def B : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then X * B ((n + 2) / 2) else B ((n + 2) / 2) + B ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- Membership in A391251: `k ≥ 1` and `B(k,x)^2` is a Stern polynomial. -/
def InSeq (k : ℕ) : Prop := 1 ≤ k ∧ ∃ m : ℕ, B m = B k ^ 2

/-- `k` is a binary palindrome. -/
def IsBinPal (k : ℕ) : Prop := Nat.digits 2 k = (Nat.digits 2 k).reverse

/-- Conjecture: the odd terms of A391251 are exactly the binary palindromes of the form
`(2^n - 1)^(2e - 1)` with `n, e ≥ 1`. -/
theorem main :
    {k : ℕ | InSeq k ∧ Odd k} =
      {k : ℕ | IsBinPal k ∧ ∃ n e : ℕ, 1 ≤ n ∧ 1 ≤ e ∧ k = (2 ^ n - 1) ^ (2 * e - 1)} := by
  sorry

end OMA.S_oeis_a391251
