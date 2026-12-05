import Mathlib

/-!
# OEIS A179697: binary reverse-and-add/subtract fixed points

Source: https://oeis.org/A179697
Credit: Sudharsan Rajendiran

A179697 lists the numbers `k` which, in base 2, satisfy
`abs(k + reverse(k) - reverse(k + reverse(k))) = abs(k - reverse(k)) + reverse(abs(k - reverse(k))) = k`.
The OEIS entry states the conjecture (Michael S. Branicky, Nov 2026) that all terms have binary
expansions with prefix 1011 and suffix 11010 (checked for the terms `a(1), ..., a(498)`).

Conventions: `rev m` reverses the binary digits of `m` (`Nat.ofDigits 2` of the reversed
`Nat.digits 2 m`, so leading zeros of the reversal are dropped and `rev 0 = 0`); absolute values are
taken in `ℤ`. The terms are positive (`k = 0` satisfies the equations trivially and is excluded).
The binary prefix 1011 says the four most significant binary digits are 1, 0, 1, 1, i.e. the
reversed little-endian digit list starts with `[1, 0, 1, 1]`; the suffix 11010 says `k % 32 = 26`.
-/

namespace OMA.S_oeis_a179697

/-- Reversal of the binary digits of `m`. -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 2 (Nat.digits 2 m).reverse

/-- The defining property of A179697. -/
def P (k : ℕ) : Prop :=
  0 < k ∧
    |(k : ℤ) + rev k - rev (k + rev k)| = k ∧
    ((k : ℤ) - rev k).natAbs + rev ((k : ℤ) - rev k).natAbs = k

/-- Every term of A179697 has binary prefix 1011 and binary suffix 11010. -/
theorem main : ∀ k : ℕ, P k → (Nat.digits 2 k).reverse.take 4 = [1, 0, 1, 1] ∧ k % 32 = 26 := by
  sorry

end OMA.S_oeis_a179697
