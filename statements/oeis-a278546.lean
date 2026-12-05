import Mathlib

/-!
# OEIS A278546: even numbers that are not a sum of at most 3 antipalindromes

Source: https://oeis.org/A278546
Credit: Sudharsan Rajendiran

A278546 lists the even numbers that cannot be expressed as a sum of 3 or fewer terms of A035928
(the binary antipalindromes: numbers `n` with `BCR(n) = n`, where BCR takes the one's complement of
the binary expansion and then reverses the bit order). The entry (Jeffrey Shallit, Nov 2016) says
the 27 listed terms are conjectured to be the complete list, with no other examples below
16773120. We state: a positive even number is not a sum of at most 3 antipalindromes if and only if
it is one of the 27 listed terms.

Conventions: `Nat.digits 2 n` is the little-endian binary expansion (no leading zeros), so `n` is an
antipalindrome iff complementing every bit and reversing gives the same digit list; we require
`0 < n` (A035928 starts at 2). A sum of at most 3 terms is written as `x + y + z` where each summand
is either `0` (an unused slot) or an antipalindrome. The positive even numbers are used, matching the
search range `2, 4, 6, ...` of the entry program.
-/

namespace OMA.S_oeis_a278546

/-- `n` is a binary antipalindrome (a term of A035928): complementing the bits of `n` and
reversing them gives `n` back. -/
def IsAnti (n : ℕ) : Prop :=
  0 < n ∧ ((Nat.digits 2 n).map (fun d => 1 - d)).reverse = Nat.digits 2 n

/-- `m` is a sum of at most 3 antipalindromes (unused slots are `0`). -/
def SumAtMost3 (m : ℕ) : Prop :=
  ∃ x y z : ℕ, (x = 0 ∨ IsAnti x) ∧ (y = 0 ∨ IsAnti y) ∧ (z = 0 ∨ IsAnti z) ∧ x + y + z = m

/-- The 27 terms listed in A278546. -/
def listed : Finset ℕ :=
  {8, 18, 28, 130, 134, 138, 148, 158, 176, 318, 530, 538, 548, 576, 644, 1300, 2170, 2202, 2212,
    2228, 2230, 2248, 8706, 8938, 8948, 34970, 35082}

theorem main : ∀ m : ℕ, 0 < m → Even m → (¬ SumAtMost3 m ↔ m ∈ listed) := by
  sorry

end OMA.S_oeis_a278546
